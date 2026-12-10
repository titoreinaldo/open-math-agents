"""Optimize actual blocking angles on an affine chart with a positive Cholesky metric."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
import time
from conic import np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
from angular_search import connected
from metric_shape import starts,whitening
from free_normals import ROOT,InvalidShape,QhullError,certify
from santalo import centered


def chart(b,M):
    b,M=whitening(b,M);v,R=np.linalg.eigh(M)
    if v.min()<-1.e-6:raise InvalidShape("indefinite input")
    v=np.maximum(v,1.e-9)[::-1];return b@R[:,::-1],np.diag(v/v[0])


def scores(a,M):
    d=a[None,:,:]-a[:,None,:]
    h=np.sqrt(np.maximum(0,(a*(a@M)).sum(axis=1)))
    k=np.sqrt(np.maximum(0,(d*(d@M)).sum(axis=2)))
    den=h[:,None]*k
    z=np.einsum("ic,ijc->ij",a@M,d)/np.maximum(den,1.e-18)
    z[den<1.e-13]=-3.
    return z


class PhysicalFit:
    def __init__(self,b,M,i,j):
        self.b=b.copy();self.i=i;self.j=j;n=len(b)
        ids=np.asarray(list(combinations(range(n),4)))
        v=abs(np.linalg.det(b[ids[:,1:]]-b[ids[:,:1]]))
        fixed=set(ids[v.argmax()]);self.free=np.array([i for i in range(n) if i not in fixed])
        self.last=3*len(self.free)
        diag=np.diag(M)
        self.x0=np.r_[self.b[self.free].ravel(),np.log(diag[1:]/diag[0])/2,0.,0.,0.,0.]
        self.x0[-1]=self.eval(tuple(self.x0))[0].min()

    def unpack(self,x):
        b=self.b.copy();b[self.free]=x[:self.last].reshape(-1,3)
        u,v,a,d,e=x[self.last:-1];T=np.array([[1.,0.,0.],[a,1.,0.],[d,e,1.]])
        scales=np.exp([0.,u,v]);L=T*scales
        J=np.zeros((5,3,3));J[0,:,1]=L[:,1];J[1,:,2]=L[:,2]
        J[2,1,0]=1.;J[3,2,0]=1.;J[4,2,1]=scales[1]
        B=J@L.T+L@J.transpose(0,2,1)
        return b,L@L.T,B

    @lru_cache(maxsize=3)
    def eval(self,xx):
        x=np.array(xx);b,M,B=self.unpack(x);n=len(self.i)
        try:a,J=centered(b)
        except (InvalidShape,QhullError,np.linalg.LinAlgError):return np.full(n,-3.),np.zeros((n,len(x)))
        i,j=self.i,self.j;u=a[i];v=b[j]-b[i];p=u@M;q=v@M
        hh=(p*u).sum(axis=1);kk=(q*v).sum(axis=1)
        if min(hh.min(),kk.min())<2.e-15:return np.full(n,-3.),np.zeros((n,len(x)))
        den=np.sqrt(hh*kk);s=(u*q).sum(axis=1)/den
        gu=q/den[:,None]-p*(s/hh)[:,None];gv=p/den[:,None]-q*(s/kk)[:,None]
        G=-np.einsum("ic,fck->ifk",gu,J);idx=np.arange(n);G[idx,i]+=gu-gv;G[idx,j]+=gv
        du=np.einsum("ic,mcj,ij->im",u,B,u);dv=np.einsum("ic,mcj,ij->im",v,B,v)
        cross=np.einsum("ic,mcj,ij->im",u,B,v)
        grad=cross/den[:,None]-(s/2)[:,None]*(du/hh[:,None]+dv/kk[:,None])
        return s-x[-1],np.c_[G[:,self.free].reshape(n,-1),grad,-np.ones(n)]

    def solve(self,radius,it,rng,control):
        x=self.x0
        if control:
            w=rng.normal(size=len(x));e=1.e-7
            fd=(self.eval(tuple(x+e*w))[0]-self.eval(tuple(x-e*w))[0])/(2*e)
            err=np.max(abs(fd-self.eval(tuple(x))[1]@w))
            print("physical angle derivative error",err,flush=True)
            assert err<2.e-3
        bounds=[(z-radius,z+radius) for z in x[:self.last]]+[
            (max(-14.,z-2.8),min(4.,z+2.8)) for z in x[self.last:self.last+2]]+[(-1.,1.)]*3+[(-1.,1.)]
        c=np.r_[np.zeros(len(x)-1),-1.]
        res=minimize(lambda a:c@a,x,jac=lambda a:c,method="SLSQP",
            constraints=dict(type="ineq",fun=lambda a:self.eval(tuple(a))[0],jac=lambda a:self.eval(tuple(a))[1]),
            bounds=bounds,options=dict(ftol=5.e-12,maxiter=it))
        b,M,_=self.unpack(res.x);a,_=centered(b);sc,(r,i,j)=connected(scores(a,M))
        return b,M,sc,r,i,j


def run(o):
    n=o.size;folder=ROOT/".desk"/"global";rng=np.random.default_rng(o.seed);tm=time.monotonic()
    pool=starts(n,folder)
    for glob in ("metric-shape","epigraph","actual-angle"):
        for f in folder.glob(f"{glob}-{n}-*.json"):
            t=json.loads(f.read_text());pool.append((f.stem,np.array(t["b"]),np.array(t["metric"])))
    scored=[]
    for name,b,M in pool:
        try:b,M=chart(b,M);a,_=centered(b);sc,_=connected(scores(a,M))
        except (InvalidShape,QhullError,np.linalg.LinAlgError):continue
        scored.append((sc,name,b,M))
    scored.sort(key=lambda t:-t[0]);assert scored
    best=-2.;checked=False
    for k in range(o.runs):
        idx=(k//5)%min(20,len(scored)) if k%5 in (0,1,2) else rng.integers(len(scored))
        if k%5==4 and best>-2.:source,b,M="incumbent",bestb.copy(),bestM.copy()
        else:_,source,b,M=scored[idx];b=b.copy();M=M.copy()
        try:
            if k%5 in (2,4):
                # Replace a polar vertex by one near a different boundary edge.
                co=ConvexHull(b);edges={tuple(sorted((int(i),int(j)))) for row in co.simplices
                                         for i,j in zip(row,np.roll(row,-1))}
                l=int(rng.integers(n));i,j=list(sorted(edges))[int(rng.integers(len(edges)))]
                if l not in (i,j):
                    h=rng.uniform(.25,.75);v=(1-h)*b[i]+h*b[j]
                    b[l]=v*(1+rng.uniform(.02,.16))+rng.normal(0,.035,3)
            for h in range(o.phases):
                b,M=chart(b,M);a,_=centered(b);ss=scores(a,M)
                noise=.035 if (k%5==1 and h==0) or (k%5==3 and h==1) else 0
                r,i,j=connected(ss+rng.normal(0,noise,ss.shape))[1]
                model=PhysicalFit(b,M,i,j)
                b,M,sc,r,i,j=model.solve(o.radius*(1+.5*h),o.iterations,rng,not checked);checked=True
                if sc>best or (k%10==0 and h+1==o.phases):
                    print("trial",k,"stage",h,"source",source,"actual angular margin",sc,
                          "seconds",round(time.monotonic()-tm,1),flush=True)
                if sc>best:
                    best=sc;bestb=b.copy();bestM=M.copy()
                    (folder/f"actual-angle-{n}-{o.seed}.json").write_text(json.dumps(
                        dict(b=b.tolist(),metric=M.tolist(),margin=sc,root=int(r),source=source)))
                if sc>2.e-8:
                    a,_=centered(b);pts=a[ConvexHull(a).vertices]@np.linalg.cholesky(M)
                    loc=certify(pts,1,dict(seed=o.seed,start=k,source=source))
                    if loc:print("exact verified witness",loc,flush=True);return
        except (InvalidShape,QhullError,np.linalg.LinAlgError):continue


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--size",type=int,default=13);a.add_argument("--runs",type=int,default=50)
    a.add_argument("--seed",type=int,default=38177);a.add_argument("--iterations",type=int,default=140)
    a.add_argument("--radius",type=float,default=.4);a.add_argument("--phases",type=int,default=3);run(a.parse_args())
