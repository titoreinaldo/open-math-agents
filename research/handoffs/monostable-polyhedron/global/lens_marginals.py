"""Check all support labels and linear transport of facet moments in angular boxes."""

import argparse
import json
from pathlib import Path
import time
import numpy as np
from lens_exact import Enclosure
from slice_gram import arrays
from trees import depths,parents,trees


def margins(vals):
    # For any solid its cone masses H/3 form a barycentric distribution
    # at zero with individual weights at most 1/4.
    ranked=np.sort(vals,axis=0)
    m=-ranked[-4:].sum(axis=0)
    # For each source, -a_i/3 belongs to the convex hull of the other
    # labels with individual weights at most 10/27.
    for i,src in enumerate(vals):
        hi=np.sort(np.delete(vals,i,axis=0),axis=0)
        m=np.maximum(m,-9*src-10*(hi[-1]+hi[-2])-7*hi[-3])
    return m.max(axis=1)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--step",type=int,default=2)
    ap.add_argument("--rad",type=int,default=60)
    ap.add_argument("--z",type=int,default=30)
    ap.add_argument("--dirs",type=int,default=60)
    ap.add_argument("--missing",action="store_true")
    args=ap.parse_args();n=args.size;start=time.monotonic()
    root=Path(__file__).resolve().parents[1]/".desk"/"global"
    g=Enclosure(n,args.step,args.rad,args.z,args.dirs)
    table=trees(n)
    ix=json.loads((root/"combined-ten.json").read_text())["remaining"] if args.missing else range(len(table))
    closed=[];opened=[]
    for c,i in enumerate(ix):
        p=parents(table[i]);ds=depths(p)
        for s in sorted(range(1,n),key=lambda j:-ds[j]):
            if ds[s]<4:break
            boxes,v=arrays(g,p,s)
            if boxes and (margins(v)<=0).any():opened.append((i,s));break
        else:
            closed.append(i);continue
        if ds[s]<4:closed.append(i)
        if c%50==0:print("processed",c+1,"covered",len(closed),"elapsed",round(time.monotonic()-start,1),flush=True)
    name=f"lens-marginals-{n}-{args.step}-{args.rad}-{args.z}-{args.dirs}.json"
    (root/name).write_text(json.dumps(dict(excluded=closed,open=opened)))
    print("covered",len(closed),"open",len(opened),"elapsed",round(time.monotonic()-start,1),flush=True)
