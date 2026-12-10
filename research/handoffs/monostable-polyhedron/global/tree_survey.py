"""Search other rooted blocker topologies using free turns, heights and support radii."""

import argparse
from functools import lru_cache
import json
from itertools import combinations
import time

from free_normals import ROOT,InvalidShape,QhullError,certify,data,gram,np
from trees import depths,parents,trees
from scipy.optimize import minimize


def path(p,k):
    t=[]
    while k>0:t.append(k);k=p[k]
    return t[::-1]


def seed(p,rng,run):
    n=len(p);d=depths(p);leaves=[i for i in range(1,n) if i not in p[1:]]
    paths={i:path(p,i) for i in leaves}
    choices=[]
    for i,j in combinations(leaves,2):
        a,b=paths[i],paths[j];common=len(set(a)&set(b))
        choices.append((len(a)+len(b)-2*common+.45*min(len(a),len(b))-common,i,j))
    if choices:
        order=sorted(choices,reverse=True)
        _,i,j=order[rng.integers(min(len(order),1+run%3))]
        pp,qq=paths[i],paths[j]
    else:
        pp=[];qq=paths[leaves[0]]
    common=set(pp)&set(qq)
    angle=np.full(n,np.nan);angle[0]=0
    for h in sorted(common):
        angle[h]=angle[p[h]]+rng.uniform(-.17,.17)
    for sign,chain in ((-1,pp),(1,qq)):
        branch=[x for x in chain if x not in common]
        if not branch:continue
        dr=np.linspace(.63,.36,len(branch))*rng.uniform(.85,1.15,len(branch))
        other=qq if sign==-1 else pp
        target=rng.uniform(2.45,3.15) if len(other)-len(common)>1 else rng.uniform(4.0,5.3)
        dr*=target/dr.sum()
        for h,delta in zip(branch,dr):angle[h]=angle[p[h]]+sign*min(1.20,delta)
    for i in range(1,n):
        if not np.isfinite(angle[i]):
            j=p[i]
            direction=np.sign(angle[j]) if abs(angle[j])>.25 else rng.choice((-1,1))
            if rng.random()<.30:direction=-direction
            angle[i]=angle[j]+direction*rng.uniform(.15,.55)
    inc=angle[1:]-angle[list(p[1:])]
    z=np.zeros(n)
    for sgn,chain in ((-1,pp),(1,qq)):
        for t,h in enumerate(reversed(chain)):
            if h not in common:z[h]=sgn*(-1.)**t*max(.001,.68**(t*t*.6))
    for h in range(1,n):
        if abs(z[h])<.001:z[h]=rng.uniform(-.12,.12)
    z+=rng.normal(0,.08,n)
    # Choose the cap chart after the starting heights. Its fixed scale and two
    # shears leave the rank-two blocking inequalities unchanged.
    cap=int(max(range(2,n),key=lambda j:abs(z[j])))
    z/=z[cap];z[0]=z[1]=0.
    return inc,z,cap,leaves


class Family:
    def __init__(self,p,cap):
        n=self.n=len(p);self.p=p;self.cap=cap
        self.free=[i for i in range(n) if i not in (0,1,cap)]
        self.A=np.zeros((n,n-1),dtype=float)
        for i,j in enumerate(p[1:],1):self.A[i]=self.A[j];self.A[i,i-1]=1.
        self.lo=np.r_[np.full(n-1,-1.47),np.full(n-3,-6.),np.zeros(n-1)]
        self.hi=np.r_[np.full(n-1,1.47),np.full(n-3,6.),np.full(n-1,.25)]

    def support(self,x):
        d=x[:self.n-1];s=x[-(self.n-1):]
        ang=self.A@d
        r=np.exp(self.A@(np.log(np.cos(d))-.00008-s))
        l=np.zeros(self.n);l[self.cap]=1.;l[self.free]=x[self.n-1:-(self.n-1)]
        return np.column_stack((l,r*np.cos(ang),r*np.sin(ang)))

    @lru_cache(maxsize=3)
    def eval(self,tx):
        x=np.array(tx);n=self.n;b=self.support(x)
        try:g,dg,vol,faces=data(b)
        except (InvalidShape,QhullError):return 100.,np.zeros(len(x))
        v=b[:,1:];perp=np.column_stack((-v[:,1],v[:,0]))
        h=np.einsum("fij,fj->if",dg[:,:,1:],v)@self.A
        j=np.einsum("fij,fj->if",dg[:,:,1:],perp)@self.A
        jac=np.column_stack((-h*np.tan(x[:n-1])+j,dg[self.free,:,0].T,-h))
        return .5*g@g,g@jac


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=13);ap.add_argument("--seed",type=int,default=717)
    ap.add_argument("--min-leaves",type=int,default=2);ap.add_argument("--max-leaves",type=int,default=4)
    ap.add_argument("--runs",type=int,default=200);ap.add_argument("--iterations",type=int,default=160)
    args=ap.parse_args();n=args.size;rng=np.random.default_rng(args.seed);tab=trees(n)
    ids=[]
    for i,t in enumerate(tab):
        p=parents(t);leaves=n-len(set(p[1:]))
        if args.min_leaves<=leaves<=args.max_leaves and max(depths(p))>=5:ids.append(i)
    rng.shuffle(ids);best=100.;t=time.monotonic();answers=[]
    for it in range(args.runs):
        i=ids[it%len(ids)];p=parents(tab[i]);d,z,cap,leaves=seed(p,rng,it//len(ids))
        f=Family(p,cap);x=np.r_[d,z[f.free],rng.uniform(0,.008,n-1)]
        x=np.clip(x,f.lo+1e-7,f.hi-1e-7)
        r=minimize(lambda x:f.eval(tuple(x)),x,jac=True,method="L-BFGS-B",bounds=list(zip(f.lo,f.hi)),
                   options=dict(maxiter=args.iterations,ftol=1.e-16,gtol=1.e-10))
        err=float(max(0,2*r.fun)**.5);answers.append([int(i),err])
        if err<best or it%50==0:
            print("trial",it,"tree",i,"leaves",len(leaves),"offset",err,"previous",best,
                  "seconds",round(time.monotonic()-t,1),flush=True)
        if err<best:
            best=err
            (ROOT/".desk"/"global"/f"survey-best-{n}-{args.seed}.json").write_text(json.dumps(
                 dict(best=best,tree=int(i),parent=p,cap=cap,x=r.x.tolist())))
        if err<.002:
            b=f.support(r.x)
            for xscale in (128,1024,32768):
                rr,*_=gram(b,np.array([1./xscale**2,1.,1.]))
                if np.sort(rr.max(axis=1)-1)[1]>1.e-8:
                    loc=certify(b,xscale,dict(seed=args.seed,start=it,parent=p,tree=int(i)))
                    if loc:print("EXACT",loc,flush=True);break
            else:continue
            break
    (ROOT/".desk"/"global"/f"survey-{n}-{args.seed}.json").write_text(json.dumps(answers))

