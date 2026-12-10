"""Use rigorous shadow-norm support planes to exclude entire cones of transverse lifts."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations,product
import json
from math import ceil,floor,gcd,lcm
import time
import numpy as np
from shadow_norm import LiftHull,plane_data,root
from geometry import dot


SCALE=10**9


def mul(l,h,a,b):
    p=(l*a,l*b,h*a,h*b);return min(p),max(p)


def supporting(K):
    # Evaluate a supporting linear form of the reciprocal polar volume with
    # its center restricted to this vertical line. The unrestricted reciprocal
    # dominates it in every direction of height space.
    p=tuple(F(round(float(x)*10**7),10**7) for x in K.numerical_center(None)[:2])
    guess=F(round(float(K.numerical_center(p)[2])*10**9),10**9);eps=F(1,10**9)
    while True:
        lo=(*p,guess-eps);hi=(*p,guess+eps)
        if K.volume(lo)[1][2]<=0<=K.volume(hi)[1][2]:break
        eps*=2
    # For y=(p,t), V'(t)=4 V(t) E(Z). The unique zero is bracketed.
    den=[sorted((h-dot(a,lo),h-dot(a,hi))) for a,h in K.planes]
    assert min(u for u,v in den)>0
    z=[sorted((F(n[2],a),F(n[2],b))) for (n,h),(a,b) in zip(K.planes,den)]
    V0=F(0);V1=F(0);out=[[F(0),F(0)] for _ in K.b]
    for (i,j,k,w),own in zip(K.tri,K.owner):
        ww=(F(w,den[i][1]*den[j][1]*den[k][1]),F(w,den[i][0]*den[j][0]*den[k][0]))
        low,high=mul(*ww,z[i][0]+z[j][0]+z[k][0],z[i][1]+z[j][1]+z[k][1])
        out[own][0]+=low;out[own][1]+=high
        V0+=ww[0];V1+=ww[1]
    # d(1/V)/dz_i = (1/V^2) integral_Fi Z / |a_i| dA.
    return [mul(a,b,F(6,V1**2),F(6,V0**2)) for a,b in out]


def primitive(v):
    g=gcd(*v);return tuple(t//g for t in v) if g else tuple(v)


def between(a,b):
    m=sum(map(abs,a));n=sum(map(abs,b))
    return primitive(tuple(v*n+w*m for v,w in zip(a,b)))


def cover(d,free,start,end,limit,depth_limit,output):
    m=len(free);n=len(d);eye=np.eye(m,dtype=int).tolist()
    dirs=[tuple(tuple(s*int(x) for x in e) for s,e in zip((1,*signs),eye)) for signs in product((-1,1),repeat=m-1)]
    def poly(z):
        length=sum(map(abs,z));u=[F(0)]*n
        for i,k in enumerate(free):u[k]=F(z[i],length)
        return LiftHull([(*p,h) for p,h in zip(d,u)])
    @lru_cache(maxsize=40000)
    def upper(z):
        h=poly(z);assert not h.flat
        return ceil(SCALE*h.bounds((F(0),F(0)))[1])
    cache=[];samples=[];splits={};covered=[];opened=[];number=0;t=time.monotonic();maxdepth=0
    def dotlow(s,z):
        return sum((s[i][0] if v>=0 else s[i][1])*v for i,v in enumerate(z))
    def adequate(s,vs,targets):
        return min(dotlow(s,v)-h for v,h in zip(vs,targets))>0
    def recurse(vs,key,level):
        nonlocal number,maxdepth
        if number>=limit:
            opened.append(key);return
        number+=1;maxdepth=max(maxdepth,level)
        targets=[upper(v)*sum(map(abs,v)) for v in vs]
        for j in reversed(range(len(cache))):
            if adequate(cache[j],vs,targets):
                covered.append((key,j));return
        u=np.asarray(vs,dtype=float);u/=np.abs(u).sum(axis=1)[:,None]
        s=primitive(tuple(np.rint(u.mean(axis=0)*50000).astype(int).tolist()))
        if not any(s):s=vs[0]
        K=poly(s);sf=supporting(K)
        gf=[(floor(SCALE*sf[i][0]),ceil(SCALE*sf[i][1])) for i in free]
        j=len(cache);cache.append(gf);samples.append(s)
        if adequate(gf,vs,targets):covered.append((key,j));return
        if level>=depth_limit:
            opened.append(key);return
        a,b=max(combinations(range(m),2),key=lambda ij:np.sum((u[ij[0]]-u[ij[1]])**2))
        splits[key]=(a,b)
        mid=between(vs[a],vs[b])
        if number%120==0:
            print("nodes",number,"certified cones",len(covered),"partial",len(opened),
                  "depth",maxdepth,"seconds",round(time.monotonic()-t,1),flush=True)
        for pos in (a,b):
            vv=list(vs);vv[pos]=mid;recurse(tuple(vv),key+str(int(pos==b)),level+1)
    for i,cone in enumerate(dirs):
        if start<=i<end:
            recurse(cone,str(i)+"/",0)
            print("orthant",i,"nodes",number,"certified leaves",len(covered),"unresolved",len(opened),
                  "seconds",round(time.monotonic()-t,1),flush=True)
    with gzip.open(output,"wt",encoding="utf-8") as file:
        json.dump(dict(free=free,start=start,end=end,checked=number,covered=covered,open=opened,
                       gradients=cache,samples=samples,splits=splits,upper_values=upper.cache_info().misses),file,separators=(",",":"))
    print("total nodes",number,"covered",len(covered),"unresolved",len(opened),
          "directions",upper.cache_info().misses,"depth",maxdepth,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--id",type=int,default=2);ap.add_argument("--free",type=int,nargs="+")
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int,default=64)
    ap.add_argument("--limit",type=int,default=2000);ap.add_argument("--depth",type=int,default=25)
    o=ap.parse_args();d,z=plane_data(o.id)
    free=o.free or list(range(3,len(d)))
    assert len(set(free))==len(free)
    output=root/".desk"/"global"/f"shadow-cover-{o.id}-{'_'.join(map(str,free))}-{o.start}-{o.end}.json.gz"
    cover(d,free,o.start,o.end,o.limit,o.depth,output)
