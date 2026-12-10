"""Exact axial moment enclosures for arbitrary slopes of a twofold-symmetric profile."""
import argparse
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import gcd,lcm
from pathlib import Path
import json
import time

base=Path(__file__).resolve().parents[1]/".desk"/"global"


def line(a,b,c):
    terms=list(map(F,(a,b,c)));d=lcm(*(x.denominator for x in terms));v=tuple(int(x*d) for x in terms)
    g=gcd(*v);return tuple(x//g for x in v) if g else v


def point(z,q):
    d=lcm(z.denominator,q.denominator);return (d,int(z*d),int(q*d))


def cut(p,wall):
    if not p:return []
    a,b,c=wall
    val=[a*d+b*z+c*q for d,z,q in p]
    if min(val)>=0:return p
    if max(val)<=0:return []
    pp=[]
    for i,(u,f) in enumerate(zip(p,val)):
        v=p[(i+1)%len(p)];g=val[(i+1)%len(p)]
        if f>=0:pp.append(u)
        if f*g<0:
            s=tuple(f*vv-g*uu for uu,vv in zip(u,v));h=gcd(*s)
            if s[0]<0:h=-h
            pp.append(tuple(t//h for t in s))
    return pp


def exact_side(widths,dist,a,b):
    # For q>=0 the vertical fiber width is the positive part of the
    # lower envelope of these planes. Distances are prescribed bounds.
    forms=list(dict.fromkeys((widths[i][0]+widths[j][0],widths[i][1]+widths[j][1],dd)
                             for (i,j),dd in dist.items()))
    # Keep one smallest parallel plane, including zero-distance pairs.
    chosen={}
    for x,y,d in forms:
        key=(y,d)
        if key not in chosen or x<chosen[key]:chosen[key]=x
    forms=[(x,y,d) for (y,d),x in chosen.items()]
    qlim=min(max(u+v*a,u+v*b)/d for u,v,d in forms if d>0)
    if qlim<=0:return F(0),F(0)
    domain=[point(a,F(0)),point(b,F(0)),point(b,qlim),point(a,qlim)]
    val=F(0);vol=F(0)
    for i,(u,v,d) in enumerate(forms):
        poly=cut(domain,line(u,v,-d))
        for j,(aa,bb,cc) in enumerate(forms):
            if j!=i and poly:poly=cut(poly,line(aa-u,bb-v,d-cc))
        if len(poly)<3:continue
        vs=[(F(z,w),F(q,w)) for w,z,q in poly]
        hs=[u+v*z-d*q for z,q in vs];assert min(hs)>=0
        z0,q0=vs[0]
        for j in range(1,len(vs)-1):
            z1,q1=vs[j];z2,q2=vs[j+1];A=(z1-z0)*(q2-q0)-(z2-z0)*(q1-q0)
            assert A>=0
            ht=hs[0]+hs[j]+hs[j+1]
            vol+=A*ht/6
            val+=A*((z0+z1+z2)*ht+z0*hs[0]+z1*hs[j]+z2*hs[j+1])/24
    return val,vol


def widths(profile):
    return [(1/b,-h/b) for h,b in profile]


def problem(profile,box):
    ends=list(combinations_with_replacement(range(len(box)),2))
    lo={(i,j):max(0,box[i][0]-box[j][1],box[j][0]-box[i][1]) if i!=j else F(0) for i,j in ends}
    hi={(i,j):max(box[i][1]-box[j][0],box[j][1]-box[i][0]) if i!=j else F(0) for i,j in ends}
    return widths(profile),lo,hi,1/min(h for h,b in profile)


def bounds(profile,box):
    w,lo,hi,zmin=problem(profile,box)
    neg,_=exact_side(w,hi,zmin,F(0));pos,_=exact_side(w,lo,F(0),F(1))
    return 2*(neg+pos)


def read(n,seed):
    rec=json.loads((base/f"strip-profile-{n}-{seed}.json").read_text())
    p=[(F(round(row[1]*10**6),10**6),F(round(row[2]*10**6),10**6)) for row in rec["planes"][1:n+1]]
    assert min(b for h,b in p)>0 and min(h for h,b in p)<0
    return p,[F(round(x*10**6),10**6) for x in rec["slopes"]]


def control(n,seed):
    import sys
    sys.path.insert(0,str(base.parents[1]))
    from geometry import Solid
    p,v=read(n,seed);rows=[((F(0),F(1),F(0)),1)]
    for sign in (-1,1):
        for (h,b),s in zip(p,v):rows.append(((sign*b*s,h,sign*b),1))
    P=Solid(rows);want=P.centroid[1]*P.volume6/6
    w,lo,hi,l=problem(p,[(s,s) for s in v]);assert lo==hi
    pairs=[exact_side(w,lo,l,F(0)),exact_side(w,lo,F(0),F(1))]
    actual=2*sum(m for m,v in pairs);volume=2*sum(v for m,v in pairs)
    assert actual==want and 6*volume==P.volume6
    print("axial moment and volume match independent exact tetrahedral integration for",2*n+1,
          "planes; signed centroid",float(want/volume),flush=True)


def run(o):
    n=o.layers;profile,slopes=read(n,o.seed)
    pairs=list(combinations(range(n),2));tm=time.monotonic();result={};total=0
    for pi,(a,b) in enumerate(pairs):
        if not o.start<=pi<o.end:continue
        box=[(F(0),F(1)) for _ in range(n)]
        box[a]=(F(0),F(0));box[b]=(F(1),F(1));queue=[(box,0,"")]
        leaves=[];opened=[];best=None
        while queue:
            box,d,k=queue.pop();v=bounds(profile,box);total+=1
            if v<0:
                leaves.append(k)
                if best is None or v>best:best=v
            elif d<o.depth:
                j=max(range(n),key=lambda l:box[l][1]-box[l][0])
                l,h=box[j];cut0=(l+h)/2
                for bit,z in enumerate(((l,cut0),(cut0,h))):
                    b2=box.copy();b2[j]=z;queue.append((b2,d+1,k+str(bit)))
            else:opened.append(k)
        assert sum(F(1,2**len(k)) for k in leaves+opened)==1
        result[str(pi)]=dict(closed=leaves,unresolved=opened)
        print("extreme pair",a,b,"leaves",len(leaves),"unresolved",len(opened),
              "evaluated",total,"seconds",round(time.monotonic()-tm,1),flush=True)
        f=base/f"strip-box-{n}-{o.seed}-{o.start}-{o.end}-{o.depth}.json"
        f.write_text(json.dumps(dict(profile=[[str(x) for x in v] for v in profile],pairs=result)))


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--control",action="store_true");a.add_argument("--layers",type=int,default=5)
    a.add_argument("--seed",type=int,default=86125);a.add_argument("--depth",type=int,default=12)
    a.add_argument("--start",type=int,default=0);a.add_argument("--end",type=int,default=50);o=a.parse_args()
    if o.control:control(o.layers,o.seed)
    else:run(o)

