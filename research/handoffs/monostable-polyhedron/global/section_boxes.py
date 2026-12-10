"""Outward angular triangle-area bounds for central sections of every tree in a box."""

import argparse
import json
from pathlib import Path
import time
import numpy as np
from lens_exact import Enclosure,Q,ceildiv
from lens_marginals import margins
from slice_gram import arrays
from trees import depths,parents,trees


def section_margins(vals):
    # Each equal-width sector shares the area factor sin(delta)/2.
    # Normalize remaining reciprocal support products in arbitrary fixed units.
    n,bins,directions=vals.shape
    half=directions//2
    scale=10**5
    const=scale*Q**2
    h=vals.max(axis=0)
    if h.max()>8*Q:raise ValueError("unexpected scale")
    valid=h.min(axis=1)>0
    safe=np.maximum(1,h)
    low=const//(safe*np.roll(safe,-1,axis=1))
    # A single linear supporting functional positive on both rays of
    # a sector bounds its area from above. Its intersection with the
    # rays gives a triangle. Use both actual and virtual normals -a_i/3.
    L=-np.roll(vals,half,axis=2)
    virtual=(-vals)//3
    Z=np.maximum(np.concatenate((L,virtual),axis=0),0)
    pr=(Z*np.roll(Z,-1,axis=2)).max(axis=0)
    # A Lipschitz lower bound on h between the two sample endpoints
    # is also available even if their maximizing labels differ.
    # Use only the triangle bound here, which does not need sin or pi.
    upper=ceildiv(const,np.maximum(pr,1))
    # Infinite or extremely large upper bounds cannot yield rejection.
    # Limit lower sums independently, then replace such upper entries
    # with a value known to exceed the largest tested lower total.
    low=np.minimum(low,10**11)
    cap=10**11*directions+1
    upper=np.where(pr>0,np.minimum(upper,cap),cap)
    def semi(x):
        y=np.concatenate((np.zeros((bins,1),dtype=np.int64),x,x[:,:half-1]),axis=1).cumsum(axis=1)
        return y[:,half:]-y[:,:-half]
    tests=np.roll(semi(low),half,axis=1)-3*semi(upper)
    return np.where(valid,tests.max(axis=1),10**9)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--tree",type=int)
    ap.add_argument("--step",type=int,default=2)
    ap.add_argument("--rad",type=int,default=60)
    ap.add_argument("--z",type=int,default=30)
    ap.add_argument("--dirs",type=int,default=60)
    args=ap.parse_args();n=args.size;start=time.monotonic()
    root=Path(__file__).resolve().parents[1]/".desk"/"global"
    g=Enclosure(n,args.step,args.rad,args.z,args.dirs)
    table=trees(n)
    ix=json.loads((root/"combined-ten.json").read_text())["remaining"] if args.tree is None else [args.tree]
    closed=[];opened=[];nextra=ntested=0
    for c,i in enumerate(ix):
        p=parents(table[i]);ds=depths(p);first=None
        for s in sorted(range(1,n),key=lambda j:-ds[j]):
            if ds[s]<4:break
            boxes,v=arrays(g,p,s)
            if not boxes:continue
            keep=margins(v)<=0
            if not np.any(keep):continue
            score=section_margins(v[:,keep,:])
            nextra+=int((score>0).sum());ntested+=len(score)
            if args.tree is not None:print("anchor",s,"tested",len(score),"closed",int((score>0).sum()),flush=True)
            if np.any(score<=0):first=s;break
        if first is None:closed.append(i)
        else:opened.append((i,first))
        if c%40==0:print("processed",c+1,"covered",len(closed),"extra boxes",nextra,"tested",ntested,
                          "elapsed",round(time.monotonic()-start,1),flush=True)
    name=f"section-box-{n}-{args.tree}-{args.step}-{args.rad}-{args.dirs}.json"
    (root/name).write_text(json.dumps(dict(excluded=closed,open=opened,extra=nextra,tested=ntested)))
    print("covered",len(closed),"extra boxes",nextra,"tested",ntested,"elapsed",round(time.monotonic()-start,1),flush=True)
