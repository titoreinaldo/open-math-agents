"""Verify exact pyramid witnesses from planar area and the apex-to-base centroid ratio."""

from fractions import Fraction as F
import json
from pathlib import Path
from section_depth import area2,cross,dot,vertices


def verify(f):
    p=json.loads(f.read_text())
    normals=[tuple(map(F,a)) for a in p["planes"]]
    h=normals[0][0]
    if h<0:h=-h/3
    ib,=[i for i,a in enumerate(normals) if a[0]==-3*h]
    assert h>0 and all(a[0]==h for i,a in enumerate(normals) if i!=ib)
    b=normals[ib][1:];other=[i for i in range(len(normals)) if i!=ib]
    q=[tuple(x+y/3 for x,y in zip(normals[i][1:],b)) for i in other]
    v,extreme=vertices(q)
    assert len(extreme)==len(q)==len(set(q))
    A=area2(v);assert A>0
    g=[sum((x[k]+y[k])*cross(x,y) for x,y in zip(v,v[1:]+v[:1]))/(3*A) for k in (0,1)]
    G=(dot(b,g)/(3*h),*g)
    # Work in the polar centered at the actual volume centroid. Rounding
    # the proposed sample can change that centroid and the apex direction.
    # The apex vector e is measured from G. Project onto its orthogonal
    # complement without introducing any square roots.
    a=[tuple(c/(1-dot(y,G)) for c in y) for y in normals]
    apex=(1/h,F(0),F(0));e=tuple(z-t for z,t in zip(apex,G))
    e2=dot(e,e)
    level=[dot(z,e) for z in a]
    assert level[ib]==-3 and all(level[i]==1 for i in other)
    planar=[tuple(t-k*w/e2 for t,w in zip(z,e)) for k,z in zip(level,a)]
    # Injective chart in the apex-perpendicular plane.
    omit=max(range(3),key=lambda j:abs(e[j]));keep=[j for j in range(3) if j!=omit]
    pp=[tuple(z[j] for j in keep) for z in planar]
    from section_depth import hull
    lat=hull([pp[j] for j in other])
    for i in other:
        target=tuple(-(x+y)/2 for x,y in zip(pp[i],pp[ib]))
        for l,r in zip(lat,lat[1:]+lat[:1]):
            assert cross(tuple(x-y for x,y in zip(r,l)),tuple(x-y for x,y in zip(target,l)))>=0
    maxlat=max(dot(planar[i],planar[i]) for i in other)
    statuses=[]
    for i,ai in enumerate(normals):
        scale=(1-dot(ai,G))/dot(ai,ai)
        assert scale>0
        foot=tuple(t+scale*x for t,x in zip(G,ai))
        slack=min(1-dot(aj,foot) for j,aj in enumerate(normals) if i!=j)
        assert slack
        statuses.append(slack>0)
    assert sum(statuses)==1 and len(statuses)==p["faces"] and statuses.index(True)==p["stable"]
    assert all(statuses[i] for i in other if dot(planar[i],planar[i])==maxlat)
    return len(statuses),len(v),statuses.index(True),ib


if __name__=="__main__":
    root=Path(__file__).resolve().parents[1]/".desk"/"global"
    for f in sorted(root.glob("witness-*.json")):
        if "base" in json.loads(f.read_text()):
            print(f.name,"verified faces, base vertices, stable label, base label",verify(f),flush=True)
