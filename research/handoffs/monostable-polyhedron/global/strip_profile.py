"""Search twofold-symmetric spiral solids in coordinates uniform at the thin limit."""
import argparse
from functools import lru_cache
import json
from itertools import permutations
import time
from conic import np
from scipy.optimize import minimize
from free_normals import ROOT,data,gram,certify,InvalidShape,QhullError


class Strips:
    def __init__(self,m,ends,flex=True):
        self.m=m;self.lo,self.hi=ends;self.free=[i for i in range(m) if i not in ends];self.flex=flex

    def points(self,x):
        m=self.m;d=x[:m];v=np.zeros(m);v[self.hi]=1.;v[self.free]=x[m:2*m-2]
        slack=x[2*m-2:] if self.flex else 0
        th=np.cumsum(d);r=np.exp(np.cumsum(np.log(np.cos(d))-.00003-slack))
        h=r*np.cos(th);b=r*np.sin(th);ell=b*v
        pos=np.column_stack((ell,h,b));neg=pos*np.array([-1.,1.,-1.])
        return np.row_stack(([0.,1.,0.],pos,neg)),v

    @lru_cache(maxsize=3)
    def loss(self,xx):
        x=np.array(xx);m=self.m;b,v=self.points(x)
        try:g,j,_,counts=data(b)
        except (InvalidShape,QhullError):return 10.,np.zeros(len(x))
        ray=b[1:m+1];jac=j[1:m+1,1,:]+j[m+1:,1,:]*np.array([-1,1,-1.])
        dot=(jac*ray).sum(axis=1)
        normal=np.column_stack((ray[:,1]*v,-ray[:,2],ray[:,1]))
        rot=(jac*normal).sum(axis=1)
        future=np.cumsum(dot[::-1])[::-1];theta=np.cumsum(rot[::-1])[::-1]
        grad=np.r_[-future*np.tan(x[:m])+theta,jac[self.free,0]*ray[self.free,2]]
        if self.flex:grad=np.r_[grad,-future]
        return -g[1],-grad


def run(o):
    rng=np.random.default_rng(o.seed);m=o.layers;folder=ROOT/".desk"/"global";start=time.monotonic();best=10.;checked=False
    pairs=list(permutations(range(m),2));rng.shuffle(pairs)
    for k in range(o.starts):
        lo,hi=pairs[k%len(pairs)];f=Strips(m,(lo,hi),not o.tight)
        d=np.linspace(.60,.36,m)*6/m*rng.uniform(.85,1.15,m)
        v=rng.uniform(0,1,m-2)
        if k%4==0:v=np.clip(.5+(-1.)**np.arange(m-2)*np.linspace(.025,.45,m-2)+rng.normal(0,.035,m-2),0,1)
        x=np.r_[d,v] if o.tight else np.r_[d,v,rng.uniform(0,.003,m)]
        if k%6==5 and best<1:
            lo,hi=ends;f=Strips(m,(lo,hi),not o.tight);x=inc.copy()
            x[:m]+=rng.normal(0,.02,m);x[m:2*m-2]=np.clip(x[m:2*m-2]+rng.normal(0,.1,m-2),0,1)
        if not checked and abs(f.loss(tuple(x))[0])<5:
            w=rng.normal(size=len(x));de=1.e-7
            fd=(f.loss(tuple(x+de*w))[0]-f.loss(tuple(x-de*w))[0])/(2*de)
            err=abs(fd-f.loss(tuple(x))[1]@w);print("strip derivative error",err,flush=True)
            assert err<2.e-4;checked=True
        bounds=[(.04,1.2)]*m+[(0.,1.)]*(m-2)+([] if o.tight else [(0.,.6)]*m)
        res=minimize(lambda x:f.loss(tuple(x)),x,jac=True,method="L-BFGS-B",bounds=bounds,
                     options=dict(maxiter=o.iterations,ftol=1.e-14,gtol=4.e-10,maxls=40))
        val=float(res.fun);b,v=f.points(res.x)
        if val<best:
            best=val;inc=res.x.copy();ends=(lo,hi)
            fpath=folder/f"strip-profile-{m}-{o.seed}.json"
            fpath.write_text(json.dumps(dict(gap=best,x=inc.tolist(),ends=ends,slopes=v.tolist(),planes=b.tolist())))
            print("trial",k,"axial-centroid deficit",best,"extreme slopes",ends,"seconds",round(time.monotonic()-start,1),flush=True)
        if val<.0005:
            for scale in (50,1000,100000):
                try:r,*_=gram(b,np.array([1./scale**2,1.,1.]))
                except (InvalidShape,QhullError):continue
                if np.sort(r.max(axis=1))[1]<=1.+1.e-8:continue
                pp=certify(b,scale,dict(seed=o.seed,start=k,cyclic=2,layers=m))
                if pp:print("rational witness",pp,flush=True);return
    print("trials",o.starts,"best axial-centroid deficit",best,"seconds",round(time.monotonic()-start,1),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--layers",type=int,default=6);a.add_argument("--starts",type=int,default=60)
    a.add_argument("--seed",type=int,default=86123);a.add_argument("--iterations",type=int,default=100)
    a.add_argument("--tight",action="store_true");run(a.parse_args())

