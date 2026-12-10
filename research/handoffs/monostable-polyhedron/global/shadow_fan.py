"""Use the diagonal folds of a convex projected polygon to cover all height lifts."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import gzip
import json
from math import ceil,floor,gcd,lcm
import time
from conic import np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
from shadow_norm import LiftHull,plane_data,root
from shadow_cover import SCALE,primitive,supporting
from lift_regions import det


def polygon_rays(d):
    n=len(d);order=tuple(map(int,ConvexHull(np.asarray(d,dtype=float)).vertices))
    assert len(order)==n
    def heights(i,j):
        a=d[order[i]];b=d[order[j]]
        delta=tuple(x-y for x,y in zip(b,a))
        return [det(delta,tuple(x-y for x,y in zip(c,a))) for c in d]
    for k in range(n):
        nums=heights(k,(k+1)%n)
        assert min(nums)==0 and sum(x==0 for x in nums)==2
    edges=[(i,j) for i in range(n-1) for j in range(i+2,n) if (i,j)!=(0,n-1)]
    rays=[]
    for i,j in edges:
        v=heights(i,j)
        if sum(x>0 for x in v)>sum(x<0 for x in v):v=[-x for x in v]
        den=lcm(*(x.denominator for x in v))
        rays.append(primitive(tuple(max(0,int(x*den)) for x in v)))
    ix={e:i for i,e in enumerate(edges)}
    @lru_cache(maxsize=None)
    def triangulate(a,b):
        if b<=a+2:return ((),)
        out=[]
        for k in range(a+1,b):
            ds=tuple(ix[e] for e in ((a,k),(k,b)) if e in ix)
            for left in triangulate(a,k):
                for right in triangulate(k,b):out.append(tuple(sorted(ds+left+right)))
        return tuple(out)
    tri=triangulate(0,n-1)
    assert len(set(tri))==len(tri) and all(len(set(t))==n-3 for t in tri)
    return order,rays,tri


def mixture(vs,counts):
    total=lcm(*(sum(v) for v,c in zip(vs,counts) if c))
    return primitive(tuple(sum(c*v[i]*(total//sum(v)) for c,v in zip(counts,vs) if c)
                           for i in range(len(vs[0]))))


def solve_game(matrix):
    m=matrix.shape[1]
    ids=list(dict.fromkeys([int(matrix.min(axis=1).argmax()),int(matrix.mean(axis=1).argmax()),
                            *map(int,np.argmax(matrix,axis=0))]))
    for it in range(120):
        part=matrix[ids]
        hi=linprog(np.r_[np.zeros(m),1.],A_ub=np.c_[part,-np.ones(len(part))],
            b_ub=np.zeros(len(part)),A_eq=np.array([[*([1]*m),0.]]),b_eq=[1.],
            bounds=[(0,None)]*m+[(None,None)],method="highs")
        if not hi.success:raise RuntimeError(hi.message)
        weights=np.maximum(0,-hi.ineqlin.marginals)
        alpha=[(ids[k],round(float(weights[k])*10**9)) for k in np.flatnonzero(weights>1.e-10)]
        lam=np.maximum(0.,hi.x[:m]);score=matrix@lam;k=int(score.argmax())
        if hi.fun>5.e-9 or k in ids or score[k]<=hi.fun+1.e-8:return alpha,lam
        ids.append(k)
    return alpha,lam


def run(d,start,end,limit,depth,out,passes):
    order,rays,tri=polygon_rays(d);n=len(d)
    def hull(v):
        su=sum(v)
        return LiftHull([(*p,F(h,su)) for p,h in zip(d,v)])
    @lru_cache(maxsize=None)
    def upper(v):
        return ceil(SCALE*hull(v).bounds((F(0),F(0)))[1])
    samples=[];gradients=[];ids={};garray=None
    def tangent(v):
        nonlocal garray
        if v in ids:return False
        sf=supporting(hull(v));row=tuple(floor(SCALE*l) for l,h in sf)
        ids[v]=len(samples);samples.append(v);gradients.append(row);garray=None
        return True
    for v in rays:tangent(v)
    covered={};splits={};waiting=[];num=0;tm=time.monotonic();dep=0
    def inspect(vs,trialmax):
        nonlocal garray
        vv=np.asarray(vs,dtype=float);vv/=vv.sum(axis=1)[:,None]
        upp=np.asarray([upper(v) for v in vs],dtype=float)
        for trial in range(trialmax+1):
            if garray is None:garray=np.asarray(gradients,dtype=float)
            matrix=(garray@vv.T-upp[None,:])/SCALE
            k=int(matrix.min(axis=1).argmax())
            alpha=[(k,1)];lam=None
            if matrix[k].min()<=1.e-9:alpha,lam=solve_game(matrix)
            total=sum(c for j,c in alpha)
            g=[sum(c*gradients[j][i] for j,c in alpha) for i in range(n)]
            if total>0 and all(sum(k*u for k,u in zip(g,v))>total*upper(v)*sum(v) for v in vs):
                return alpha,None
            if lam is None:raise ArithmeticError("integer disagreement")
            if trial==trialmax:break
            prop=primitive(tuple(np.rint(lam@vv*10**6).astype(int).tolist()))
            if not tangent(prop):break
        return None,lam
    def visit(vs,key,level):
        nonlocal num,dep
        if num>=limit:
            waiting.append(key);return
        num+=1;dep=max(dep,level)
        alpha,l=inspect(vs,2)
        if alpha:
            covered[key]=alpha;return
        if level>=depth:
            waiting.append(key);return
        # Insert a positive rational point of the offending simplex face.
        counts=[int(round(x*12)) if x>=.09 else 0 for x in l]
        if sum(c>0 for c in counts)<2:
            inds=np.argsort(l)[-2:];counts=[(1 if i in inds else 0) for i in range(len(vs))]
        mid=mixture(vs,counts);splits[key]=counts
        for i,c in enumerate(counts):
            if c:
                v=list(vs);v[i]=mid
                visit(tuple(v),key+"/"+str(i),level+1)
    todo=list(range(start,min(end,len(tri))))
    for p in range(passes):
        nexttodo=[]
        for ix in todo:
            vs=tuple(rays[i] for i in tri[ix]);alpha,_=inspect(vs,1 if p==0 else 0)
            if alpha:covered[str(ix)]=alpha
            else:nexttodo.append(ix)
        todo=nexttodo
        print("pass",p,"original cones",min(end,len(tri))-start,"still open",len(todo),
              "forms",len(gradients),"seconds",round(time.monotonic()-tm,1),flush=True)
    for j,ix in enumerate(todo):
        visit(tuple(rays[i] for i in tri[ix]),str(ix),0)
        if j%15==0:print("chart",ix,"nodes",num,"certified",len(covered),"open",len(waiting),
                          "forms",len(samples),"depth",dep,"seconds",round(time.monotonic()-tm,1),flush=True)
    with gzip.open(out,"wt",encoding="utf-8") as file:
        json.dump(dict(order=order,start=start,end=min(end,len(tri)),rays=rays,covered=covered,
                       splits=splits,open=waiting,samples=samples),file,separators=(",",":"))
    print("original cones",min(end,len(tri))-start,"certified leaves",len(covered),
          "open",len(waiting),"endpoint estimates",upper.cache_info().misses,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--id",type=int,default=2);ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--end",type=int,default=1430);ap.add_argument("--limit",type=int,default=15000)
    ap.add_argument("--depth",type=int,default=22);ap.add_argument("--passes",type=int,default=2)
    o=ap.parse_args();d,_=plane_data(o.id)
    run(d,o.start,o.end,o.limit,o.depth,root/".desk"/"global"/f"fan-{o.id}-{o.start}-{o.end}.json.gz",o.passes)
