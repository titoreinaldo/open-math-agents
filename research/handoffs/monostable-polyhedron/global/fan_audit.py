"""Replay fold cones and certify a neighborhood of each excluded projected configuration."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import ceil,comb
import time
from shadow_norm import LiftHull,plane_data,root
from shadow_fan import polygon_rays
from shadow_audit import solid,testgradient
from shadow_cover import SCALE
from section_depth import vertices


def audit(o):
    log=json.loads(gzip.decompress((root/".desk"/"global"/o.file).read_bytes()))
    d,_=plane_data(o.id);order,rays,tri=polygon_rays(d);n=len(d)
    assert list(order)==log["order"] and [list(v) for v in rays]==log["rays"]
    diagonals=[(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
    # Verify a complete fan of triangulations by noncrossing and the Catalan count.
    assert len(tri)==len(set(tri))==comb(2*(n-2),n-2)//(n-1)
    for t in tri:
        assert len(t)==len(set(t))==n-3
        es=[diagonals[k] for k in t]
        assert all(not(i<h<j<l or h<i<l<j) for (i,j),(h,l) in combinations(es,2))
    for diag,z in zip(diagonals,rays):
        i,j=(order[k] for k in diag);a,b=d[i],d[j]
        lv=[(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]) for c in d]
        # A fold on either side differs only by an affine height function.
        compare=[max(F(0),v) for v in lv]
        if any((u==0)!=(v==0) for u,v in zip(z,compare)):compare=[max(F(0),-v) for v in lv]
        assert all(x*sum(compare)==y*sum(z) for x,y in zip(z,compare))
    @lru_cache(maxsize=None)
    def poly(z):
        length=sum(z);return LiftHull([(*p,F(h,length)) for p,h in zip(d,z)])
    @lru_cache(maxsize=None)
    def upper(z):
        K=poly(z);t=F(round(float(K.numerical_center((0,0))[2])*10**12),10**12)
        p=(0,0,t);P,_,_=solid(K.b,p)
        G=P.centroid[2];err=min(G*(b[2]-t) for b in K.b)
        assert 1+4*err>0
        return ceil(6*SCALE/(P.volume6*(1+4*err)))
    @lru_cache(maxsize=None)
    def gradient(h):return [lo for lo,hi in testgradient(poly(tuple(log["samples"][h])))]
    @lru_cache(maxsize=None)
    def thickness(z):
        K=poly(z);hs=[(F(h,norm[2]),norm[2]) for norm,h in K.planes if norm[2]]
        size=min(v for v,sg in hs if sg>0)-max(v for v,sg in hs if sg<0)
        assert size>0;return size
    def equal_ratio_mixture(vs,ws):
        u=tuple(sum(F(w*x[k],sum(x)) for w,x in zip(ws,vs)) for k in range(n))
        from math import lcm,gcd
        den=lcm(*(x.denominator for x in u));v=tuple(int(x*den) for x in u)
        g=gcd(*v);return tuple(x//g for x in v)
    cap=log["covered"];opened=set(log["open"]);splits=log["splits"];seen=set()
    Q,_=vertices(d);R=1/max(sum(map(abs,v)) for v in Q)
    counts=[0,0];certs=[];minfrac=F(100);minradius=F(100)
    def visit(vs,key,baseR):
        nonlocal minfrac,minradius
        assert key not in seen;seen.add(key)
        if key in opened:counts[1]+=1;return False
        if key in cap:
            alpha=cap[key];total=sum(c for h,c in alpha)
            assert total>0 and all(c>=0 for h,c in alpha)
            g=[sum(c*gradient(h)[k] for h,c in alpha) for k in range(n)]
            factor=min(F(sum(x*y for x,y in zip(v,g)),total*sum(v)*upper(v)) for v in vs)
            assert factor>1
            # The hull contains a horizontal square centered on the axis.
            # The homothetic inner and outer bounds preserve that axis.
            eta=F(1,2)
            while factor*(1-eta)**3<=(1+eta)**3:eta/=2
            minfrac=min(minfrac,factor);minradius=min(minradius,baseR*eta)
            counts[0]+=1;return True
        ws=splits[key]
        assert len(ws)==len(vs) and all(isinstance(w,int) and w>=0 for w in ws) and sum(w>0 for w in ws)>=2
        mid=equal_ratio_mixture(vs,ws);done=True
        for i,w in enumerate(ws):
            if w:
                v=list(vs);v[i]=mid
                done=visit(tuple(v),key+"/"+str(i),baseR) and done
        return done
    for j in range(log["start"],log["end"]):
        vs=tuple(rays[i] for i in tri[j]);key=str(j)
        # Each ray has heights in [0,1] and their lower-envelope triangulation
        # is common. A ray of coefficient >=1/(n-3) gives this thickness at 0.
        baseR=R*min(thickness(v) for v in vs)/(2*len(vs)) if key not in opened else 0
        if visit(vs,key,baseR):certs.append(j)
    assert seen==set(cap)|opened|set(splits)
    print("full triangulation cones",certs,"closed and open leaves",counts,
          "independent height/gradient evaluations",upper.cache_info().misses,gradient.cache_info().misses,
          "minimum reciprocal ratio",float(minfrac),"uniform coordinate perturbation",float(minradius),flush=True)
    target=root/".desk"/"global"/("replay-"+o.file[:-8]+".json")
    target.write_text(json.dumps(dict(cones=certs,closed=counts[0],open=counts[1],
                                       factor=str(minfrac),horizontal_radius=str(minradius))))


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--id",type=int,default=2);ap.add_argument("file")
    audit(ap.parse_args())
