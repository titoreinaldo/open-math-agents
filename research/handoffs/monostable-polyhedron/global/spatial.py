"""Fit a centered three-dimensional polar realization of a prescribed blocker tree."""

import argparse
from functools import lru_cache
import json
import time
from spirals import Family, solve
from free_normals import ROOT, InvalidShape, QhullError, certify, data, gram, np


class Spatial:
    def __init__(self,lengths,eps,parents=None):
        self.base=base=Family(lengths,eps)
        self.n=n=base.n
        self.eps=eps
        self.free=base.free
        self.p=np.array([i-1 for i in range(1,n)])
        self.p[lengths[0]]=0
        if parents is not None:self.p=np.asarray(parents)
        self.anc=np.zeros((n,n-1))
        for i,p in enumerate(self.p,1):
            self.anc[i]=self.anc[p]
            self.anc[i,i-1]=1.
        self.lo=np.r_[np.full(n-1,-1.45),np.full(len(self.free),-5.0),np.zeros(n-1),1.e-7]
        self.hi=np.r_[np.full(n-1,1.45),np.full(len(self.free),5.0),np.full(n-1,.28),2.5]

    def start(self,rng,run,rough):
        base=self.base
        x=base.start(rng,run)
        d=x[:self.n-1]*base.sign
        ang=base.inc@d
        lifts=base.support(x)[:,0]
        rad=(base.support(x)[:,1:]**2).sum(axis=1)**.5
        lifts/=rad
        lifts/=lifts[-1]
        dd=(ang[1:]-ang[self.p]+np.pi)%(2*np.pi)-np.pi
        z=rng.choice([.001,.009,.05,.22,.6,1.25])
        if rough:
            if run%3: lifts[self.free]*=rng.choice([-1.,1.],size=len(self.free))
            lifts[self.free]+=rng.normal(0,.35,size=len(self.free))
            dd+=rng.normal(0,.12,size=self.n-1)
        return np.clip(np.r_[dd,lifts[self.free],x[-(self.n-1):],z],self.lo+1e-8,self.hi-1e-8)

    def geometry(self,x):
        n=self.n;d=x[:n-1];z=x[-1]
        l=np.zeros(n);l[self.free]=x[n-1:n-1+len(self.free)];l[-1]=1.
        e=x[-n:-1]
        lp=l[self.p];li=l[1:]
        N=np.cos(d)+z*li*lp
        D=1.+z*li**2
        if N.min()<1.e-7:raise InvalidShape("nonpositive parent product")
        r=np.exp(self.anc@(np.log(N)-np.log(D)-np.log1p(self.eps)-e))
        theta=self.anc@d
        b=np.column_stack((r*l,r*np.cos(theta),r*np.sin(theta)))
        return b,r,N,D,lp,li

    @lru_cache(maxsize=3)
    def eval(self,tx):
        x=np.array(tx);n=self.n;z=x[-1];d=x[:n-1]
        try:
            b,r,N,D,lp,li=self.geometry(x)
            g,dg,vol,counts=data(b)
        except (InvalidShape,QhullError):
            return np.full(3,1e3),np.zeros((3,len(x)))
        h=np.einsum("fij,fj->if",dg,b)
        perp=b[:,[2,1]]*np.array([-1.,1.])
        j=np.einsum("fij,fj->if",dg[:,:,1:],perp)
        h=h@self.anc
        jd=h*(-np.sin(d)/N)+j@self.anc
        jl=dg[:,:,0].T*r
        jl[:,1:]+=h*(z*lp/N-2*z*li/D)
        for i,p in enumerate(self.p):jl[:,p]+=h[:,i]*(z*li[i]/N[i])
        jz=h@(li*lp/N-li**2/D)
        return g,np.column_stack((jd,jl[:,self.free],-h,jz))

    def projected_error(self,x):
        return np.linalg.norm(self.eval(tuple(x))[0])


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--left",type=int,default=5)
    parser.add_argument("--right",type=int,default=7)
    parser.add_argument("--seed",type=int,default=789)
    parser.add_argument("--starts",type=int,default=50)
    parser.add_argument("--iterations",type=int,default=220)
    parser.add_argument("--eps",type=float,default=.0001)
    parser.add_argument("--mode",choices=("base","signs","fork"),default="base")
    args=parser.parse_args()
    rng=np.random.default_rng(args.seed)
    best=1.e20;t=time.monotonic()
    key=f"{args.left}-{args.right}-{args.seed}"
    for i in range(args.starts):
        f=Spatial((args.left,args.right),args.eps)
        if args.mode=="fork":
            p=f.p.copy()
            sep=args.left+1
            if i%3==0:
                arm=np.arange(sep+3,f.n)
                k=int(rng.choice(arm));p[k-1]=rng.integers(max(sep,k-4),k-1)
            elif i%3==1:
                k=int(rng.integers(3,sep));p[k-1]=rng.integers(max(0,k-4),k-1)
            else:
                p[sep-1]=1
            f=Spatial((args.left,args.right),args.eps,p)
        x=f.start(rng,i,args.mode!="base")
        if i==0 and f.projected_error(x)<1000:
            y=rng.normal(size=len(x));de=1.e-7
            delta=(f.eval(tuple(x+de*y))[0]-f.eval(tuple(x-de*y))[0])/(2*de)
            assert np.allclose(delta,f.eval(tuple(x))[1]@y,rtol=3.e-5,atol=8.e-6)
        x,e=solve(f,x,args.iterations,i)
        if e<best or i%20==0:print("trial",i,"error",e,"previous",best,"z",x[-1],
                                    "seconds",round(time.monotonic()-t,1),flush=True)
        if e<best:
            best=e
            (ROOT/".desk"/"global"/f"spatial-{key}.json").write_text(json.dumps(
                dict(err=e,lengths=f.base.lengths,parent=f.p.tolist(),eps=f.eps,x=x.tolist())))
        if e<.003:
            b=f.geometry(x)[0]
            r,*_=gram(b,np.array([x[-1],1.,1.]))
            if np.sort(r.max(axis=1)-1)[1]>1.e-8:
                b=b.copy();b[:,0]*=x[-1]**.5
                loc=certify(b,1,dict(seed=args.seed,start=i,parent=f.p.tolist()))
                if loc:print("EXACT",loc,flush=True);break

