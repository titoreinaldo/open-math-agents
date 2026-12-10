"""Follow actual monostable solids while contracting one edge of their blocker tree."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
import time
from physical_angles import PhysicalFit,chart,scores
from angular_search import connected
from conic import np
from free_normals import ROOT,InvalidShape,QhullError,certify
from geometry import Solid,reshetov
from santalo import centered
from scipy.optimize import minimize


def metric_parameters(M):
    L=np.linalg.cholesky(M);L=L/L[0,0]
    return np.array([np.log(L[1,1]),np.log(L[2,2]),L[1,0],L[2,0],L[2,1]/L[1,1]])


class Contract:
    def __init__(self,b,M,child,parent,ip,jp):
        n=len(b);self.rep=np.array([i for i in range(n) if i!=child])
        own={v:j for j,v in enumerate(self.rep)};own[child]=own[parent]
        self.owner=np.array([own[j] for j in range(n)])
        self.center=b[self.rep].copy();self.center[own[parent]]=(b[parent]+b[child])/2
        self.delta=np.zeros_like(b);self.delta[child]=(b[child]-b[parent])/2;self.delta[parent]=-self.delta[child]
        ids=np.array(list(combinations(range(n-1),4)))
        triple=self.center[ids[:,1:]]-self.center[ids[:,:1]]
        fixed=set(ids[np.argmax(abs(np.linalg.det(triple)))])
        self.free=np.array([i for i in range(n-1) if i not in fixed])
        self.x0=np.r_[self.center[self.free].ravel(),metric_parameters(M),0.]
        self.blocks=np.array([np.flatnonzero(self.owner==j)[0] for j in self.free])
        self.repeat=np.flatnonzero(self.free==own[parent])
        self.more=child if own[parent] not in self.free else next(i for i in np.flatnonzero(self.owner==own[parent]) if i!=self.blocks[self.repeat[0]])
        model=self.model=PhysicalFit.__new__(PhysicalFit)
        model.b=b.copy();model.i=np.array(ip);model.j=np.array(jp)
        model.free=np.arange(n);model.last=3*n;self.last=3*len(self.free)
        self.child=child;self.parent=parent

    def lift(self,x,t):
        b=self.center.copy();b[self.free]=x[:self.last].reshape(-1,3)
        return b,b[self.owner]+t*self.delta

    def stage(self,x,t,radius,iterations,check,rng):
        model=self.model
        @lru_cache(maxsize=3)
        def both(y):
            y=np.asarray(y);_,b=self.lift(y,t)
            xf=np.r_[b.ravel(),y[self.last:]]
            val,gr=model.eval(tuple(xf));n=len(val)
            a=gr[:,:model.last].reshape(n,-1,3);v=a[:,self.blocks,:].copy()
            if len(self.repeat):v[:,self.repeat[0],:]+=a[:,self.more,:]
            return val,np.c_[v.reshape(n,-1),gr[:,model.last:]]
        x=x.copy();x[-1]=0.;x[-1]=both(tuple(x))[0].min()
        if check:
            w=rng.normal(size=len(x));de=1.e-7
            fd=(both(tuple(x+de*w))[0]-both(tuple(x-de*w))[0])/(2*de)
            err=np.max(abs(fd-both(tuple(x))[1]@w))
            print("contraction derivative maximum error",err,flush=True)
            assert err<.002
        bounds=[(h-radius,h+radius) for h in x[:self.last]]+[
            (max(-14.,z-1.6),min(5.,z+1.6)) for z in x[self.last:self.last+2]]+[
            (z-.65,z+.65) for z in x[self.last+2:-1]]+[(-1.,1.)]
        c=np.r_[np.zeros(len(x)-1),-1.]
        ans=minimize(lambda y:c@y,x,jac=lambda y:c,method="SLSQP",
                     constraints=dict(type="ineq",fun=lambda y:both(tuple(y))[0],jac=lambda y:both(tuple(y))[1]),
                     bounds=bounds,options=dict(ftol=5.e-11,maxiter=iterations))
        if not np.isfinite(ans.x).all():return x
        return ans.x

    def reduced(self,x):
        b,full=self.lift(x,0.)
        _,M,_=self.model.unpack(np.r_[full.ravel(),x[self.last:]])
        a,_=centered(b);margin,tree=connected(scores(a,M))
        return margin,b,M,tree


def sources(base):
    out=[("Reshetov",np.array(reshetov().polar,float))]
    for f in sorted(base.glob("witness-14-*.json")):
        v=json.loads(f.read_text())
        if 'contract' in v:continue
        P=Solid([(tuple(F(x) for x in h),F(1)) for h in v["planes"]])
        assert P.statuses().count("stable")==1 and "boundary" not in P.statuses()
        out.append((f.stem,np.array(P.polar,float)))
    return out


def run(o):
    base=ROOT/".desk"/"global";rng=np.random.default_rng(o.seed);t0=time.monotonic();cases=[]
    for name,b in sources(base):
        b,M=chart(b,np.eye(3));a,_=centered(b);g,(root,ii,jj)=connected(scores(a,M))
        if g<=0:continue
        for e,(i,j) in enumerate(zip(ii,jj)):
            cases.append((name,b,M,int(i),int(j),np.delete(ii,e),np.delete(jj,e)))
    if o.control:
        b=cases[0][1];M=cases[0][2]
        a,_=centered(b);_,(_,ip,jp)=connected(scores(a,M));n=len(b)
        split=np.r_[b,[b[0]+np.array([.008,-.006,.011])]]
        cases=[("split control",split,M,n,0,ip,jp)]
    else:
        rng.shuffle(cases);cases=cases[o.offset:o.offset+o.runs]
    best=-2.;checked=False
    for run,(name,b,M,c,p,i,j) in enumerate(cases):
        hit=False
        try:
            q=Contract(b,M,c,p,i,j);x=q.x0
            steps=[.8,.55,.3,.14,.05,.01,.001] if not o.control else [.5,.01]
            for t in steps:
                x=q.stage(x,t,o.radius,o.iterations,not checked,rng);checked=True
                sc,red,metric,tree=q.reduced(x)
                if sc>best:
                    best=sc
                    if not o.control:(base/f"contraction-13-{o.seed}-{o.offset}.json").write_text(json.dumps(
                        dict(b=red.tolist(),metric=metric.tolist(),margin=sc,source=name,contract=[c,p],t=t)))
                    print("trial",run,"source",name,"merge",c,p,"separation",t,"actual reduced margin",sc,flush=True)
                if sc>1.e-7:
                    centered_red,_=centered(red)
                    loc=certify(centered_red@np.linalg.cholesky(metric),1,
                                dict(seed=o.seed,start=run+o.offset,source=name,contract=[c,p]))
                    if loc:print("exact verified recovered witness",loc,flush=True);return
            # At the endpoint the larger solid has become an ordinary smaller
            # one. Reoptimize its actual blocker tree with its own volume centroid.
            for _ in range(2):
                red,metric=chart(red,metric);a,_=centered(red);_,(_,i,j)=connected(scores(a,metric))
                fit=PhysicalFit(red,metric,i,j)
                red,metric,sc,r,i,j=fit.solve(o.radius*1.6,o.iterations,rng,False)
            if sc>best:
                best=sc;print("trial",run,"endpoint refit",sc,flush=True)
                (base/f"contraction-13-{o.seed}-{o.offset}.json").write_text(json.dumps(
                    dict(b=red.tolist(),metric=metric.tolist(),margin=sc,source=name,contract=[c,p],t=0)))
            if sc>1.e-7:
                a,_=centered(red);loc=certify(a@np.linalg.cholesky(metric),1,dict(seed=o.seed,start=run+o.offset,source=name,contract=[c,p]))
                if loc:print("exact verified recovered witness",loc,flush=True);return
        except (InvalidShape,QhullError,np.linalg.LinAlgError,ValueError) as error:
            if o.control:raise
        if run%5==4:print("finished trials",run+1,"best actual reduced margin",best,"seconds",round(time.monotonic()-t0,1),flush=True)
    if o.control:raise AssertionError("positive control did not recover its known witness")


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--control",action="store_true");a.add_argument("--offset",type=int,default=0)
    a.add_argument("--runs",type=int,default=25);a.add_argument("--seed",type=int,default=83451)
    a.add_argument("--iterations",type=int,default=75);a.add_argument("--radius",type=float,default=.32);run(a.parse_args())
