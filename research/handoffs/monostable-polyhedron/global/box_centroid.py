"""An exact first-moment enclosure for intervals of normalized polar coordinates."""

import argparse
from fractions import Fraction as F
from itertools import combinations,product
import json
from pathlib import Path
import sys
import time

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from geometry import cross,dot,planar_hull,subtract


def chart(a,r=0):
    pair=max(combinations((j for j in range(len(a)) if j!=r),2),
             key=lambda ij:abs(dot(a[r],cross(a[ij[0]],a[ij[1]]))))
    inds=[r,*pair]
    b,c,d=[a[i] for i in inds]
    det=dot(b,cross(c,d))
    if not det:raise ValueError("polar has rank below three")
    dual=[cross(c,d),cross(d,b),cross(b,c)]
    return inds,[tuple(F(dot(x,v),det) for v in dual) for x in a]


def clip(faces,n,offset):
    """Clip bounded convex polygon faces and reconstruct the planar cut face."""
    D={p:dot(n,p)-offset for face in faces for p in face}
    if not D or max(D.values())<=0:return faces
    if min(D.values())>=0:return []
    out=[];section=set()
    for face in faces:
        poly=[]
        for a,b in zip(face,face[1:]+face[:1]):
            x,y=D[a],D[b]
            if x<=0:
                poly.append(a)
                if x==0:section.add(a)
            if x*y<0:
                v=tuple(F(x*t-y*s,x-y) for s,t in zip(a,b))
                section.add(v);poly.append(v)
        if len(poly)>2:out.append(poly)
    if len(section)>2:
        face=planar_hull(section,n)
        if len(face)>2:out.append(face)
    return out


def orthant(signs):
    intervals=[(0,1) if s>0 else (-3,0) for s in signs]
    verts=list(product(*intervals));faces=[]
    for i,interval in enumerate(intervals):
        norm=[int(j==i) for j in range(3)]
        for val in interval:
            faces.append(planar_hull([v for v in verts if v[i]==val],norm))
    return faces


def moments(faces):
    m=[F(0)]*3;vol=F(0)
    for face in faces:
        a=face[0]
        for b,c in zip(face[1:-1],face[2:]):
            d=abs(dot(a,cross(b,c)))
            vol+=d
            for i in range(3):m[i]+=d*(a[i]+b[i]+c[i])
    return vol,m   # volume times 6 and first moments times 24


def enclosure(intervals):
    lower=[F(0)]*3;upper=[F(0)]*3;vmin=vmax=F(0)
    for signs in product((-1,1),repeat=3):
        start=orthant(signs);inner=outer=start
        for lo,hi in intervals:
            a=tuple(hi[k] if s>0 else lo[k] for k,s in enumerate(signs))
            b=tuple(lo[k] if s>0 else hi[k] for k,s in enumerate(signs))
            inner=clip(inner,a,1);outer=clip(outer,b,1)
        vi,mi=moments(inner);vo,mo=moments(outer)
        assert vi<=vo
        vmin+=vi;vmax+=vo
        for k,s in enumerate(signs):
            low,high=(mi[k],mo[k]) if s>0 else (mo[k],mi[k])
            assert low<=high
            lower[k]+=low;upper[k]+=high
    return lower,upper,vmin,vmax


def coordinate_box(q,inds,eps):
    return [(v,v) if i in inds else (tuple(c-eps for c in v),tuple(c+eps for c in v))
            for i,v in enumerate(q)]


if __name__=="__main__":
    from geometry import reshetov
    ap=argparse.ArgumentParser()
    ap.add_argument("--widths",type=F,nargs="+",default=[F(0),F(1,100),F(1,20)])
    ap.add_argument("--control",action="store_true");args=ap.parse_args()
    base=root/".desk"/"global";tests=[]
    for f in sorted(base.glob("affine-False-*.json")):
        raw=json.loads(f.read_text())["points"]
        tests.append((f.stem,[(F(x,10**6),F(y,10**6),F(z,100)) for x,y,z in raw],0))
    if args.control:
        P=reshetov();tests.append(("Reshetov",P.polar,P.statuses().index("stable")))
    for name,a,r in tests:
        inds,q=chart(a,r)
        # Cramer's rule bounds the two non-root coordinates for every chart.
        assert all(abs(v[j])<=1 for v in q for j in (1,2))
        for e in args.widths:
            t=time.monotonic();L,H,v0,v1=enclosure(coordinate_box(q,inds,e))
            bad=any(x>0 or y<0 for x,y in zip(L,H))
            if name=="Reshetov":
                assert not bad
                if not e:
                    assert not any(L) and not any(H)
                    det=abs(dot(a[inds[0]],cross(a[inds[1]],a[inds[2]])))
                    assert v0==v1==det*P.volume6
            print(name,"radius",str(e),"excludes centroid",bad,"anchors",inds,"moment intervals",
                  [(round(float(x),6),round(float(y),6)) for x,y in zip(L,H)],"seconds",round(time.monotonic()-t,2),flush=True)
