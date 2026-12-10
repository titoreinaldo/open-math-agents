"""Certify volume first moments for unknown transverse lifts of fixed planar normals."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import time
from box_centroid import clip,moments,root
from geometry import dot


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def contains_origin(a,b,c):
    w=[det(a,b),det(b,c),det(c,a)]
    return min(w)>0 or max(w)<0


def lower_domain(d,J):
    # In this shear the selected polar face lies at transverse height -1.
    # Its three planar normals surround 0, making Z=-1 a global support.
    a,b,c=(d[j] for j in J);assert contains_origin(a,b,c)
    tr=[(F(q[1]-p[1],det(p,q)),F(p[0]-q[0],det(p,q))) for p,q in ((a,b),(b,c),(c,a))]
    e=[(x,y,F(0)) for x,y in tr];h=[(4*x,4*y,F(3)) for x,y in tr]
    apex=(F(0),F(0),F(-1))
    neg=[e]+[[apex,e[i-1],e[i]] for i in range(3)]
    pos=[e,h]+[[e[i-1],h[i-1],h[i],e[i]] for i in range(3)]
    return neg,pos


def regions(d,J,intervals):
    neg,pos=lower_domain(d,J)
    ff=[]
    for sign,domain in ((-1,neg),(1,pos)):
        inner=outer=domain
        for i,v in enumerate(d):
            if i in J:continue
            lower,upper=intervals[i]
            assert -1<=lower<=upper<=3
            tight,loose=(upper,lower) if sign>0 else (lower,upper)
            inner=clip(inner,(*v,tight),1)
            outer=clip(outer,(*v,loose),1)
        ff.append((inner,outer))
    return ff


def lower_bound(ff,w):
    total=F(0)
    for inner,outer in ff:
        _,a=moments(clip(inner,tuple(-v for v in w),0))
        _,b=moments(clip(outer,w,0))
        total+=dot(w,a)+dot(w,b)
    return total


def directions(d):
    out=[(0,0,1),(1,0,0),(0,1,0)]+[(x,y,0) for x,y in d]
    return list(dict.fromkeys([tuple(s*v for v in w) for s in (-1,1) for w in out]))


def normalized(data):
    # Normalize a real lifted configuration for the independent exact control.
    d=[q[:2] for q in data];z=[q[2] for q in data]
    for J in combinations(range(len(d)),3):
        i,j,k=J
        if not contains_origin(d[i],d[j],d[k]):continue
        A=tuple(a-b for a,b in zip(d[j],d[i]));B=tuple(a-b for a,b in zip(d[k],d[i]))
        den=det(A,B);u=z[j]-z[i];v=z[k]-z[i]
        slope=(F(u*B[1]-v*A[1],den),F(A[0]*v-B[0]*u,den))
        h=dot(slope,d[i])-z[i]
        if h<=0:continue
        zz=[(t-dot(slope,q))/h for t,q in zip(z,d)]
        if min(zz)==-1:return d,J,h,zz
    raise ValueError("no triangular lower face strictly straddles the chosen direction")


def control():
    from geometry import reshetov
    P=reshetov()
    d,J,h,z=normalized([tuple(q[k] for k in (1,2,0)) for q in P.polar])
    assert max(z)<=3
    regs=regions(d,J,[(c,c) for c in z])
    sumvol=sum(moments(inside)[0] for inside,_ in regs)
    assert sumvol==h*P.volume6,(float(sumvol),float(h*P.volume6))
    dirs=directions(d)
    assert all(lower_bound(regs,w)==0 for w in dirs)
    lohi=[(c,c) if j in J else (max(F(-1),c-F(1,20)),min(F(3),c+F(1,20))) for j,c in enumerate(z)]
    r=regions(d,J,lohi)
    assert max(lower_bound(r,w) for w in dirs)<=0
    return J,len(dirs)


if __name__=="__main__":
    opt=argparse.ArgumentParser()
    opt.add_argument("--control",action="store_true");opt.add_argument("--id",type=int,default=2)
    opt.add_argument("--pieces",type=int,default=1);opt.add_argument("--limit",type=int)
    o=opt.parse_args()
    if o.control:print("exact zero centroid, volume and interval directions",control(),flush=True)
    else:
        loc=root/".desk"/"global";f=sorted(loc.glob("affine-False-*.json"))[o.id]
        d=[tuple(F(c,10**6) for c in q[:2]) for q in json.loads(f.read_text())["points"]]
        n=len(d);Jset=[j for j in combinations(range(n),3) if contains_origin(*(d[k] for k in j))]
        assert all(det(a,b) for a,b in combinations(d,2)) # excludes the edge-through-zero case
        ds=directions(d);closed=[];t=time.monotonic()
        for J in Jset[:o.limit]:
            box=[(-1,-1) if j in J else (-1,3) for j in range(n)]
            ff=regions(d,J,box);best,w=max((lower_bound(ff,w),w) for w in ds)
            if best>0:closed.append(J)
            print("lower face",J,"best signed moment",float(best),"eliminated",best>0,flush=True)
        print("initial faces",len(Jset),"closed",len(closed),"elapsed",round(time.monotonic()-t,1),flush=True)
