"""Replay a shadow cover using exact intersections of supporting planes and face integration."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import product
import json
from math import ceil,floor
from pathlib import Path
import time
from conic import np
from scipy.spatial import ConvexHull
from shadow_norm import LiftHull,plane_data,root
from geometry import dot,cross,planar_hull,subtract,Solid
from shadow_cover import SCALE,primitive


def solid(b,p):
    a=[subtract(q,p) for q in b];active=[int(k) for k in ConvexHull(np.asarray(a,dtype=float)).vertices]
    P=Solid([(a[k],1) for k in active])
    assert all(dot(a[k],v)<=1 for k in set(range(len(a)))-set(active) for v in P.vertices)
    return P,a,active


def crossweights(K,p):
    P,a,active=solid(K.b,p);out=[]
    for j,f in zip(active,P.facets):
        vs=planar_hull(f,a[j]);b=vs[0]
        for u,v in zip(vs[1:-1],vs[2:]):
            w=abs(dot(b,cross(u,v)));out.append((j,w,(b[2],u[2],v[2])))
    assert sum(t for _,t,_ in out)==P.volume6
    return out


def testgradient(K):
    p=tuple(F(round(float(x)*10**7),10**7) for x in K.numerical_center(None)[:2])
    t=F(round(float(K.numerical_center(p)[2])*10**12),10**12)
    raw=crossweights(K,(*p,t));eps=F(1,10**12)
    def derivative(h):
        sm=F(0)
        for j,w,z in raw:
            ds=[1-h*c for c in z];assert min(ds)>0
            sm+=w*sum(c/u for c,u in zip(z,ds))/(ds[0]*ds[1]*ds[2])
        return sm
    while not derivative(-eps)<=0<=derivative(eps):eps*=2
    lows=[F(0)]*len(K.b);his=[F(0)]*len(K.b);wlo=F(0);whi=F(0)
    for j,w,z in raw:
        W=V=w;g=h=F(0)
        for c in z:
            a,b=sorted((1-eps*c,1+eps*c));assert a>0
            W/=b;V/=a
            q,r=sorted((c/a,c/b));g+=q;h+=r
        bounds=[x*y for x in (W,V) for y in (g,h)]
        lows[j]+=min(bounds);his[j]+=max(bounds);wlo+=W;whi+=V
    out=[]
    for l,h in zip(lows,his):
        data=[6*v/q**2 for v in (l,h) for q in (wlo,whi)]
        out.append((floor(min(data)*SCALE),ceil(max(data)*SCALE)))
    return out


def check(file,idx):
    data=json.loads(gzip.decompress(file.read_bytes()));free=data["free"];m=len(free)
    d,_=plane_data(idx);n=len(d)
    def hull(v):
        length=sum(map(abs,v));z=[F(0)]*n
        for j,k in enumerate(free):z[k]=F(v[j],length)
        return LiftHull([(*p,h) for p,h in zip(d,z)])
    @lru_cache(maxsize=None)
    def upper(v):
        K=hull(v);p=(F(0),F(0));t=F(round(float(K.numerical_center(p)[2])*10**12),10**12)
        P,_,_=solid(K.b,(*p,t))
        low=1+4*min(P.centroid[2]*(v[2]-t) for v in K.b);assert low>0
        return ceil(6*SCALE/(P.volume6*low))
    @lru_cache(maxsize=None)
    def grad(j):
        exact=testgradient(hull(data["samples"][j]))
        return [exact[k] for k in free]
    adaptive="J" in data;closed=data["covered"] if adaptive else dict(data["covered"])
    openkeys=set(data["open"]);splits=data["splits"];seen=set()
    def visit(vs,key):
        assert key not in seen;seen.add(key)
        if key in closed:
            alpha=closed[key] if adaptive else [(closed[key],1)]
            assert alpha and all(c>=0 for j,c in alpha) and sum(c for j,c in alpha)>0
            total=sum(c for j,c in alpha)
            for v in vs:
                lhs=sum(c*sum(a*(lo if a>=0 else hi) for a,(lo,hi) in zip(v,grad(j))) for j,c in alpha)
                assert lhs>total*sum(map(abs,v))*upper(v),(key,v)
            return
        if key in openkeys:return
        split=splits[key]
        i,j=split[:2];a,b=vs[i],vs[j];f=split[2] if adaptive else 2
        mid=primitive(tuple(f*x*sum(map(abs,b))+(4-f)*y*sum(map(abs,a)) for x,y in zip(a,b)))
        for k,pos in enumerate((i,j)):
            vs2=list(vs);vs2[pos]=mid;visit(tuple(vs2),key+str(k))
    eye=tuple(tuple(int(i==j) for j in range(m)) for i in range(m))
    if adaptive:visit(eye,"r")
    else:
        for k,sign in enumerate(product((-1,1),repeat=m-1)):
            if data["start"]<=k<data["end"]:
                vs=tuple(tuple(v*x for x in row) for row,v in zip(eye,(1,*sign)));visit(vs,str(k)+"/")
    assert seen==set(closed)|set(splits)|openkeys
    return len(closed),len(openkeys),upper.cache_info().misses,grad.cache_info().misses


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--id",type=int,default=2);ap.add_argument("file")
    o=ap.parse_args();t=time.monotonic();result=check(root/".desk"/"global"/o.file,o.id)
    print("certified cones, remaining cones, independently integrated heights and supporting forms",
          result,"seconds",round(time.monotonic()-t,1),flush=True)
