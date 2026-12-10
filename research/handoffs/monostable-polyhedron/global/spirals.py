"""Search polar blocker trees with planar directions and freely fitted third coordinates."""

from functools import lru_cache
import argparse
import time

from free_normals import ROOT, InvalidShape, QhullError, certify, data, gram, np
from scipy.optimize import least_squares, minimize

CONTROL_D = [np.deg2rad([35.02,27.39,25.21,22.33,20.55]),
             np.deg2rad([32.33,23.81,20.31,19.54,19.83,17.47,17.36,18.49])]
CONTROL_L = [[0,0,-.16,.439,-.536],[0,0,0,.038,-.16,.366,-.612,.658]]


class Family:
    def __init__(self,lengths,eps=1.e-4):
        self.lengths = tuple(lengths)
        self.n = n = 1+sum(lengths)
        self.eps = eps
        self.sign = np.repeat([-1.,1.],lengths)
        self.inc = np.zeros((n,n-1),dtype=float)
        self.arms = []
        first=1
        for length in lengths:
            end=first+length
            ids=np.arange(first,end)
            self.arms.append(ids)
            self.inc[first:end,first-1:end-1]=np.tril(np.ones((length,length)))
            first=end
        # The two linear shears in the lifted coordinate set root and end of
        # the first angular step at height zero. The absolute scale is free.
        self.free = np.array([i for i in range(n) if i not in (0,1,n-1)])
        self.template=np.zeros(n);self.template[-1]=1.
        self.lo=np.r_[np.full(n-1,np.deg2rad(3)),np.full(len(self.free),-4.),
                      np.full(n-1,0.)]
        self.hi=np.r_[np.full(n-1,np.deg2rad(67)),np.full(len(self.free),4.),
                      np.full(n-1,.16)]

    def support(self,x):
        d=x[:self.n-1]
        l=self.template.copy()
        l[self.free]=x[self.n-1:self.n-1+len(self.free)]
        s=x[-(self.n-1):]
        ang=self.inc@(d*self.sign)
        rad=np.exp(self.inc@(np.log(np.cos(d))-np.log1p(self.eps)-s))
        q=rad[:,None]*np.column_stack((np.cos(ang),np.sin(ang)))
        return np.column_stack((l,q))

    def start(self,rng,run):
        d=[];l=[0.]
        for k,m in enumerate(self.lengths):
            a=CONTROL_D[k]
            pos=(np.arange(m)+.5)/m
            dt=np.interp(pos,(np.arange(len(a))+.5)/len(a),a)*len(a)/m
            lifts=np.array(CONTROL_L[k])
            # Put alternating rising magnitudes at the FAR ends of the arms.
            if m<=len(lifts):zz=lifts[-m:].copy()
            else:zz=np.r_[np.zeros(m-len(lifts)),lifts]
            zz/=CONTROL_L[1][-1]
            if run:
                dt=dt*rng.uniform(.85,1.16)*rng.uniform(.8,1.2,size=m)
                zz=zz*rng.uniform(.65,1.35,size=m)+rng.normal(0,.1 if run%3 else .4,m)
            d.extend(dt);l.extend(zz)
        slack=np.full(self.n-1,.002 if not run else rng.uniform(0,.012))
        return np.clip(np.r_[d,np.array(l)[self.free],slack],self.lo+1e-8,self.hi-1e-8)

    @lru_cache(maxsize=3)
    def eval(self,tx):
        x=np.array(tx); b=self.support(x)
        try:
            g,dg,vol,counts=data(b)
        except (InvalidShape,QhullError):
            # Reject an unbounded trial, retaining a finite objective for SciPy.
            return np.full(3,1e3),np.zeros((3,len(x)))
        d=x[:self.n-1]
        v=b[:,1:]
        perp=np.column_stack((-v[:,1],v[:,0]))
        h=np.einsum("fij,fj->if",dg[:,:,1:],v)
        j=np.einsum("fij,fj->if",dg[:,:,1:],perp)
        jd=-(h@self.inc)*np.tan(d)+(j@self.inc)*self.sign
        js=-h@self.inc
        return g,np.hstack((jd,dg[self.free,:,0].T,js))

    def projected_error(self,x):
        return np.linalg.norm(self.eval(tuple(x))[0])


def solve(f,x,iterations,stage=0):
    def fun(t):
        return f.eval(tuple(t))[0]
    def jac(t):
        return f.eval(tuple(t))[1]
    if stage%2==0:
        rr=least_squares(fun,x,jac=jac,bounds=(f.lo,f.hi),method="trf",
                         max_nfev=iterations,gtol=1.e-12,ftol=1.e-13,xtol=1.e-13)
    else:
        def obj(t):
            g,j=f.eval(tuple(t))
            return .5*g@g,g@j
        rr=minimize(obj,x,method="L-BFGS-B",jac=True,bounds=list(zip(f.lo,f.hi)),
                    options={"maxiter":iterations,"ftol":1.e-16,"gtol":1.e-12,"maxls":45})
    return rr.x,f.projected_error(rr.x)


if __name__=="__main__":
    import json
    parser=argparse.ArgumentParser()
    parser.add_argument("--left",type=int,default=5)
    parser.add_argument("--right",type=int,default=7)
    parser.add_argument("--seed",type=int,default=829)
    parser.add_argument("--starts",type=int,default=30)
    parser.add_argument("--iterations",type=int,default=250)
    parser.add_argument("--eps",type=float,default=.0001)
    args=parser.parse_args()
    f=Family((args.left,args.right),args.eps)
    rng=np.random.default_rng(args.seed)
    x=f.start(rng,0)
    y=rng.normal(size=len(x))
    de=1.e-7
    delta=(f.eval(tuple(x+de*y))[0]-f.eval(tuple(x-de*y))[0])/(2*de)
    assert np.allclose(delta,f.eval(tuple(x))[1]@y,rtol=5.e-6,atol=2.e-6)
    best=1.e20
    t=time.monotonic()
    key=f"{args.left}-{args.right}-{args.seed}"
    for i in range(args.starts):
        x=f.start(rng,i)
        x,e=solve(f,x,args.iterations,i)
        if e<best or i%12==0:
            print("trial",i,"error",e,"previous best",best,"elapsed",round(time.monotonic()-t,1),flush=True)
        if e<best:
            best=e
            (ROOT/".desk"/"global"/f"spiral-{key}.json").write_text(json.dumps(
                dict(err=e,lengths=f.lengths,eps=f.eps,x=x.tolist())))
        if e<.002:
            b=f.support(x)
            for xscale in (128,1024,8192):
                r,*_=gram(b,np.array([1./xscale**2,1.,1.]))
                if np.sort(r.max(axis=1)-1)[1]>1.e-9:
                    loc=certify(b,xscale,dict(seed=args.seed,start=i,arms=f.lengths))
                    if loc:print("EXACT",loc,flush=True);sys_exit=True;break
            else:continue
            break

