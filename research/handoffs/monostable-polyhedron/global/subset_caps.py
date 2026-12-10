"""Screen two- and three-face supports with a mass-dependent cap on every other face."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import time
import numpy as np
from harmonic_slacks import localization_check
from lens_exact import Enclosure,Q,ceildiv
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays
from strong_scan import name,orbits
from trees import trees,parents


def cap_screen(V,sizes,sharp=False,cones=False):
    if cones:
        from opposite_cones import widths,sorted_caps,cone_score
        T=widths(V)
    if sharp:from marginal_order import losses
    n,B,W=V.shape;half=W//2
    U=V.max(axis=0);valid=np.min(U,axis=1)>0;safe=np.maximum(U,1)
    lower=-np.roll(V,half,axis=2)
    # 3/7, 3/2, 73/27, 1/3 and the alpha upper bound 37/64
    # are represented exactly by this common mass unit.
    D=64*7*27*10;C=10*D//9
    win=np.zeros(B,dtype=bool);which={}
    lens={}
    for i,k in combinations(range(n),2):
        sp=np.minimum(4*D,(np.maximum(0,lower[i]-V[k])*D//safe).max(axis=1))
        sm=np.minimum(4*D,(np.maximum(0,lower[k]-V[i])*D//safe).max(axis=1))
        # E|U|/2 = E(U-positive). Each conditional half-body has mean
        # at least a quarter of its height. Optimize over its allowed mass.
        bound=np.maximum(27*np.maximum(sp,sm)//64,sp*sm//np.maximum(1,sp+sm))
        extra=losses(sp,sm) if sharp else None
        if sharp:bound=np.maximum(bound,extra.min(axis=0))
        lens[i,k]=sp,sm,bound,extra
    for r in sizes:
        for ids in combinations(range(n),r):
            low=D*(4-r)//r
            other=np.sort(V[[j for j in range(n) if j not in ids]],axis=0)[-3:][::-1]
            inner=np.sort(V[list(ids)],axis=0)[::-1]
            if cones:sv,sw=sorted_caps(V,ids,T)
            if r==2:
                # All five probability intervals must be impossible.
                ranges=[(a,min(a+2,37)) for a in range(27,37,2)]
                i,k=ids;sp,sm,_,sharper=lens[i,k]
            else:ranges=[(0,0)]
            everything=np.ones(B,dtype=bool)
            for a,b in ranges:
                if r==2:
                    tight=np.maximum(a*sp//64,(64-b)*sm//64)
                    if sharp:tight=np.maximum(tight,sharper[(a-27)//2])
                    m=np.maximum(a*V[i]+(64-a)*V[k],b*V[i]+(64-b)*V[k])
                else:
                    tight=np.maximum.reduce([lens[e][2] for e in combinations(ids,2)])
                    m=37*inner[0]+27*inner[1]
                high=3*D-tight
                # For fixed W, maximize the weighted score by assigning at
                # most min(10/9,3(W+1)/10) to each remaining normal in order.
                # The support function is piecewise affine in W. Its only
                # interior breakpoints in [0,3] are the three listed below
                # and the changes at W=k*(10/9), already outside that regime.
                best=np.full((B,W),-10**18,dtype=np.int64)
                for t in [np.full(B,low),high,*[np.clip(np.full(B,u),low,high)
                                    for u in (3*D//7,3*D//2,73*D//27)]]:
                    top=np.minimum(C,ceildiv(3*(t+D),10))
                    weights=[np.minimum(top,np.maximum(0,t-h*top)) for h in range(3)]
                    score=sum(wt[:,None]*v for wt,v in zip(weights,other))
                    best=np.maximum(best,score)
                refuted=(high<low)|((best+m*(D//64)).min(axis=1)<0)
                if cones:refuted|=cone_score(sv,sw,m,low,high)
                everything&=refuted
            for v in np.flatnonzero(everything&~win):which[int(v)]=ids
            win|=everything
    return win|~valid|((T>4*D).any(axis=0) if cones else False),which


def study(o):
    assert localization_check()
    base=Path(__file__).resolve().parents[1]/".desk"/"global";tm=time.monotonic()
    grid=Enclosure(o.size);table=trees(o.size)
    work=[o.tree] if o.tree is not None else [x[1] for x in
          json.loads((base/"rank-open-cases.json").read_text())[o.start:o.end]]
    out={};closed=[];tt=nn=0
    for pos,t in enumerate(work):
        p=parents(table[t]);whole=True
        for s in orbits(table[t],p):
            if o.anchor is not None and o.anchor!=s:continue
            if o.tree is None and name(base,o.size,t,s).exists():continue
            boxes,V=arrays(grid,p,s)
            if not boxes:continue
            ids=np.flatnonzero(margins(V)<=0)
            if len(ids):ids=ids[section_margins(V[:,ids])<=0]
            if not len(ids):continue
            cert,labels=cap_screen(V[:,ids],o.subsets,o.sharp,o.cones)
            out[f"{t},{s}"]={str(int(ids[k])):labels.get(k,()) for k in np.flatnonzero(cert)}
            nn+=int(cert.sum());tt+=len(ids);whole&=bool(cert.all())
        if whole:closed.append(t)
        if (pos+1)%5==0 or pos+1==len(work):
            print("trees",pos+1,"covered",len(closed),"excluded cells",nn,"of",tt,
                   "seconds",round(time.monotonic()-tm,1),flush=True)
            prefix='opposing-caps' if o.cones else 'tent-caps' if o.sharp else 'subset-caps'
            f=base/f"{prefix}-{o.size}-{o.tree}-{o.anchor}-{o.start}-{o.end}.json"
            f.write_text(json.dumps(dict(closed=closed,cells=out)))


if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--size",type=int,default=10);a.add_argument("--tree",type=int)
    a.add_argument("--anchor",type=int);a.add_argument("--start",type=int,default=0)
    a.add_argument("--end",type=int);a.add_argument("--subsets",type=int,nargs="+",default=[2,3])
    a.add_argument('--sharp',action='store_true');a.add_argument('--cones',action='store_true');study(a.parse_args())
