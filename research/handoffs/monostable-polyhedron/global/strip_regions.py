"""Exclude interval families of axial profiles, and replay every terminal box."""
import argparse
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
import json
import time
from strip_boxes import read,base,exact_side


def walls(profile,box,eps):
    # All actual axial coefficients may be greater than h-eps.
    # This worsens the positive and negative moment bounds simultaneously.
    hg=[h-eps for h,b in profile];lower=1/min(hg)
    pos=[(1/(b-eps),-hh/(b-eps)) for (h,b),hh in zip(profile,hg)]
    neg=[(1/(b+eps),-hh/(b+eps)) for (h,b),hh in zip(profile,hg)]
    ds=list(combinations_with_replacement(range(len(box)),2))
    dlo={(i,j):max(F(0),box[i][0]-box[j][1],box[j][0]-box[i][1]) if i!=j else F(0) for i,j in ds}
    dhi={(i,j):max(box[i][1]-box[j][0],box[j][1]-box[i][0]) if i!=j else F(0) for i,j in ds}
    return [(pos,dlo,F(0),F(1)),(neg,dhi,lower,F(0))]


def separate(widths,dist,zmin,zmax):
    # Independent verifier in three dimensions. Intersect the actual
    # halfspaces in coordinates (z,q,height), then integrate tetrahedra.
    from box_centroid import clip,planar_hull,moments
    terms=[(widths[j][0]+widths[k][0],widths[j][1]+widths[k][1],v) for (j,k),v in dist.items()]
    qmax=min(max(a+b*zmin,a+b*zmax)/c for a,b,c in terms if c>0)
    hmax=min(max(a+b*zmin,a+b*zmax) for a,b,c in terms)
    if min(qmax,hmax)<=0:return F(0)
    limits=[(zmin,zmax),(F(0),qmax),(F(0),hmax)]
    vertices=list(product(*limits));faces=[]
    for j in range(3):
        vec=[int(t==j) for t in range(3)]
        for x in limits[j]:faces.append(planar_hull([v for v in vertices if v[j]==x],vec))
    for a,b,c in terms:
        faces=clip(faces,(-b,c,1),a)
    # The origin is a vertex of the containing/joined-axis half-box.
    return moments(faces)[1][0]/24


def upper(profile,box,eps,audit=False):
    sides=walls(profile,box,eps)
    if audit:return 2*sum(separate(*v) for v in sides)
    return 2*sum(exact_side(*v)[0] for v in sides)


def split(box):
    k=max(range(len(box)),key=lambda i:box[i][1]-box[i][0]);l,h=box[k];m=(l+h)/2
    for v in ((l,m),(m,h)):
        out=box.copy();out[k]=v;yield out


def run(o):
    n=o.layers;eps=F(o.eps);pairs=list(combinations(range(n),2));tm=time.monotonic()
    path=base/f"strip-regions-{n}-{o.seed}-{eps.numerator}-{eps.denominator}-{o.start}-{o.end}-{o.depth}.json"
    if o.audit:
        doc=json.loads(path.read_text());profile=[tuple(map(F,v)) for v in doc["profile"]];proof=doc["proof"]
        assert F(doc["eps"])==eps and profile==read(n,o.seed)[0]
    else:profile,_=read(n,o.seed);proof={}
    assert all(b>eps for h,b in profile)
    for pi,(a,b) in enumerate(pairs):
        if not o.start<=pi<o.end:continue
        box=[(F(0),F(1)) for _ in range(n)];box[a]=(F(0),F(0));box[b]=(F(1),F(1))
        if o.audit:
            covered,unknown=proof[str(pi)];cov=set(covered);op=set(unknown)
            assert not (cov&op) and len(cov)==len(covered) and len(op)==len(unknown)
            todo=[(box,"")];seen=set()
            while todo:
                u,key=todo.pop()
                if key in op:seen.add(key);continue
                if key in cov:
                    seen.add(key);v=upper(profile,u,eps,True)
                    assert v<0,(pi,key,float(v));continue
                assert len(key)<o.depth
                todo.extend((q,key+str(k)) for k,q in enumerate(split(u)))
            assert seen==cov|op
        else:
            todo=[(box,"")];covered=[];unknown=[]
            while todo:
                u,key=todo.pop();v=upper(profile,u,eps)
                if v<0:covered.append(key)
                elif len(key)==o.depth:unknown.append(key)
                else:todo.extend((q,key+str(k)) for k,q in enumerate(split(u)))
            proof[str(pi)]=(covered,unknown)
            path.write_text(json.dumps(dict(profile=[[str(f) for f in r] for r in profile],eps=str(eps),proof=proof)))
        print("audit" if o.audit else "search","extremes",a,b,"closed",len(covered),"open",len(unknown),
              "seconds",round(time.monotonic()-tm,1),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--audit",action="store_true");a.add_argument("--layers",type=int,default=6)
    a.add_argument("--seed",type=int,default=86123);a.add_argument("--eps",default="1/2000")
    a.add_argument("--start",type=int,default=0);a.add_argument("--end",type=int,default=15)
    a.add_argument("--depth",type=int,default=22);run(a.parse_args())

