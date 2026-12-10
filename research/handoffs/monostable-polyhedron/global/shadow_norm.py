"""Certify a family of height lifts using convexity of reciprocal polar volume."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from math import gcd,lcm
import time
import numpy as np
from box_centroid import root
from geometry import dot,cross,planar_hull,subtract


class LiftHull:
    def __init__(self,vertices):
        self.b=vertices;n=len(vertices);fac={}
        D=lcm(*(x.denominator for v in vertices for x in v))
        pts=[tuple(int(t*D) for t in v) for v in vertices]
        for i,j,k in combinations(range(n),3):
            normal=cross(subtract(pts[j],pts[i]),subtract(pts[k],pts[i]))
            if not any(normal):continue
            h=dot(normal,pts[i]);v0=[dot(normal,b)-h for b in pts]
            if min(v0)*max(v0)<0 or not any(v0):continue
            if max(v0)>0:normal=tuple(-t for t in normal);h=-h
            full=[t*D for t in normal]+[h];g=gcd(*full);full=[t//g for t in full]
            fac[tuple(i for i,v in enumerate(v0) if not v)]=(tuple(full[:3]),full[3])
        self.flat=not fac
        if self.flat:return
        self.p0=tuple(sum(v[i] for v in vertices)/n for i in range(3))
        self.planes=list(fac.values());self.face=list(fac)
        vec0=[tuple(F(c,h-dot(z,self.p0)) for c in z) for z,h in self.planes]
        index={v:i for i,v in enumerate(vec0)};self.tri=[];self.owner=[]
        for j,b in enumerate(vertices):
            vv=[vec0[i] for i,ids in enumerate(self.face) if j in ids]
            if len(vv)<3:continue
            v=planar_hull(vv,subtract(b,self.p0))
            for t,u in zip(v[1:-1],v[2:]):
                ids=tuple(index[a] for a in (v[0],t,u))
                A,B,C=(self.planes[h][0] for h in ids)
                det=abs(dot(A,cross(B,C)))
                if det:self.tri.append((*ids,det));self.owner.append(j)
        assert self.tri
        self.vec=np.asarray(vec0,dtype=float);self.pf=np.asarray(self.p0,dtype=float)
        self.ii=np.array([v[:3] for v in self.tri],dtype=int)
        self.w0=abs(np.linalg.det(self.vec[self.ii]))

    def volume(self,center):
        rad=[h-dot(z,center) for z,h in self.planes]
        assert min(rad)>0
        vv=[tuple(F(c,d) for c in z) for (z,h),d in zip(self.planes,rad)]
        S=F(0);mom=[F(0)]*3
        for i,j,k,w in self.tri:
            wt=F(w,rad[i]*rad[j]*rad[k]);S+=wt
            for a in range(3):mom[a]+=wt*(vv[i][a]+vv[j][a]+vv[k][a])
        return S/6,tuple(x/(4*S) for x in mom)

    def numerical_center(self,point):
        v=self.vec;q=self.pf.copy()
        if point is not None:
            q[:2]=point;d=1-v@(q-self.pf);t=v[:,2]
            lo=(d[t<0]/t[t<0]).max();hi=(d[t>0]/t[t>0]).min()
            if not lo<hi:raise ValueError("outside projection")
            q[2]+=(lo+hi)/2
        for _ in range(26):
            h=1-v@(q-self.pf);w=self.w0/np.prod(h[self.ii],axis=1)
            w/=w.sum();tr=(v/h[:,None])[self.ii];tot=tr.sum(axis=1)
            g=w@tot/4
            M=(np.einsum("i,ij,ik->jk",w,tot,tot)+np.einsum("i,ilj,ilk->jk",w,tr,tr))/4-4*np.outer(g,g)
            de=np.linalg.solve(M,g) if point is None else np.array([0.,0.,g[2]/M[2,2]])
            if de@g<1.e-25:break
            q-=min(1.,.75/max(1.e-20,float((-v@de/h).max())))*de
        return q

    def bounds(self,point=None):
        if self.flat:return F(0),F(0)
        sf=self.numerical_center(point);scale=10**9
        s=tuple(F(round(float(x)*scale),scale) for x in sf)
        if point is not None:s=(*point,s[2])
        V,g=self.volume(s)
        # The polar volume at any center t is at least its tangent
        # V(s) * (1+4 g(s).(t-s)); minimize the tangent over an enclosure.
        if point is None:err=min(dot(g,subtract(v,s)) for v in self.b)
        else:err=min(g[2]*(v[2]-s[2]) for v in self.b)
        corr=1+4*err;assert corr>0
        return 1/V,1/(V*corr)


def plane_data(index):
    base=root/".desk"/"global";rec=json.loads(sorted(base.glob("affine-False-*.json"))[index].read_text())
    d=[tuple(F(x,10**6) for x in v[:2]) for v in rec["points"]]
    return d,[F(v[2],100) for v in rec["points"]]


def line_test(d,v,w,depth=12):
    # Both the fully centered reciprocal N* and the reciprocal N0 with
    # center restricted to the vertical line through 0 are convex in t.
    # For N0, apply Lemmas 4-5 of Meyer-Reisner with C fixed in their proof
    # of Theorem 1 and minimize polar volume only on this vertical line.
    zero=(F(0),F(0));margin=[];opened=[];leaves=[]
    @lru_cache(maxsize=None)
    def vals(t):
        K=LiftHull([(*p,a+t*b) for p,a,b in zip(d,v,w)])
        return K.bounds(zero)[1],*K.bounds()
    def rec(a,b,level):
        m=(a+b)/2;e=(b-a)/256
        ua,ub=vals(a)[0],vals(b)[0];um=(ua+ub)/2
        lo=vals(m)[1]
        gl=(lo-vals(m-e)[2])/e;gh=(vals(m+e)[2]-lo)/e
        aa=lo+gh*(a-m)-ua;bb=lo+gl*(b-m)-ub
        gap=min(aa,bb,lo-um)
        if gap>0:margin.append(gap);leaves.append((a,b));return
        if level==depth:opened.append((a,b));return
        rec(a,m,level+1);rec(m,b,level+1)
    rec(F(0),F(1),0)
    assert sum(b-a for a,b in leaves+opened)==1
    return len(leaves),opened,min(margin) if margin else None,vals.cache_info().currsize


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--id",type=int,default=2)
    ap.add_argument("--seed",type=int,default=4360);ap.add_argument("--lines",type=int,default=4)
    ap.add_argument("--depth",type=int,default=8);o=ap.parse_args();d,z=plane_data(o.id)
    rng=np.random.default_rng(o.seed);t=time.monotonic()
    for k in range(o.lines):
        w=[F(int(x),100) for x in rng.integers(-130,131,len(d))]
        nn,opened,gap,m=line_test(d,z,w,o.depth)
        print("line",k,"exact excluded intervals",nn,"remaining",len(opened),"min gap",
              None if gap is None else float(gap),"sample hulls",m,"seconds",round(time.monotonic()-t,1),flush=True)
