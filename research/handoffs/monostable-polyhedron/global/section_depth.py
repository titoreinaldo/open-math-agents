"""Exact half-plane depth in central polygonal sections of a 3D body."""

import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def hull(s):
    points=sorted(set(s))
    def chain(p):
        ans=[]
        for q in p:
            while len(ans)>1:
                a,b=ans[-2:]
                if cross((b[0]-a[0],b[1]-a[1]),(q[0]-b[0],q[1]-b[1]))>0:break
                ans.pop()
            ans.append(q)
        return ans
    return chain(points)[:-1]+chain(reversed(points))[:-1]


def vertices(normals):
    poly=hull(normals)
    if len(poly)<3:raise ValueError("unbounded section")
    v=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        d=cross(a,b)
        if d<=0:raise ValueError("unbounded section")
        v.append((F(b[1]-a[1],d),F(a[0]-b[0],d)))
    return v,poly


def area2(v):
    return sum(cross(a,b) for a,b in zip(v,v[1:]+v[:1]))


def clip(v,w):
    result=[]
    for a,b in zip(v,v[1:]+v[:1]):
        x,y=dot(w,a),dot(w,b)
        if x>=0:result.append(a)
        if x*y<0:result.append(tuple((x*z-y*t)/(x-y) for t,z in zip(a,b)))
    return result


def depth(normals):
    v,poly=vertices(normals)
    area=area2(v)
    # At an extremum the two radial endpoints of the cutting line
    # have equal length. Their active normals add to a vector normal
    # to that line. Also sample the vertex directions to cover flat
    # intervals and centrally opposite pairs with zero sum.
    W={(1,0),*( (q[1],-q[0]) for q in v )}
    for a,b in combinations(poly,2):
        w=(a[0]+b[0],a[1]+b[1])
        if any(w):W.add(w)
    best=(F(1),None)
    for w in W:
        z=area2(clip(v,w))/area
        if z>F(1,2):z=1-z;w=tuple(-t for t in w)
        if z<best[0]:best=z,w
    return best


def directions(n=6):
    from math import gcd
    for a in range(-n,n+1):
        for b in range(-n,n+1):
            for c in range(n+1):
                if not (a or b or c) or gcd(a,b,c)!=1:continue
                if c==0 and (b<0 or b==0 and a<0):continue
                yield a,b,c


def basis(w):
    i=max(range(3),key=lambda j:abs(w[j]))
    v=[]
    for j in range(3):
        if j==i:continue
        u=[0]*3;u[j]=w[i];u[i]=-w[j];v.append(tuple(u))
    return v


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--planes",type=int,default=2)
    ap.add_argument("--controls",action="store_true");args=ap.parse_args()
    root=Path(__file__).resolve().parents[1]
    tests=[]
    for f in sorted((root/".desk"/"global").glob("affine-False-*.json")):
        q=json.loads(f.read_text())["points"]
        a=[(F(x,10**6),F(y,10**6),F(z,100)) for x,y,z in q]
        tests.append((f.stem,a))
    if args.controls:
        import sys
        sys.path.insert(0,str(root))
        from geometry import reshetov
        # A diagonal coordinate change improves the directional sampling.
        tests.append(("Reshetov",[(q[0]*4096,q[1]*256,q[2]*256) for q in reshetov().polar]))
    for name,q in tests:
        known=depth([a[:2] for a in q])
        best=(F(1),None,None)
        for w in directions(args.planes):
            e=basis(w);d,cut=depth([(dot(a,e[0]),dot(a,e[1])) for a in q])
            if d<best[0]:best=d,w,cut
        print(name,"xy",round(float(known[0]),8),"checked planes minimum",round(float(best[0]),8),
              "normal",best[1],"strictly below 1/4",4*best[0]<1,flush=True)
