"""Screen entire marked trees with reproducible and exact point-free moment duals."""

import argparse
from contextlib import redirect_stdout
import gzip
import io
import json
from pathlib import Path
import time
import numpy as np
from lens_exact import Enclosure
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays
from strong_moment import Physical,solve
from trees import depths,parents,trees


def orbits(tree,p):
    def marked(j,mark):
        return (int(j==mark),tuple(sorted(marked(i,mark) for i in range(1,len(p)) if p[i]==j)))
    keys=set();out=[]
    for s in sorted(range(1,len(p)),key=lambda i:-depths(p)[i]):
        if depths(p)[s]<4:break
        sig=marked(0,s)
        if sig not in keys:keys.add(sig);out.append(s)
    return out


def candidate(grid,p,s):
    boxes,v=arrays(grid,p,s)
    if not boxes:return False
    ix=np.flatnonzero(margins(v)<=0)
    if not len(ix):return False
    return np.any(section_margins(v[:,ix,:])<=0)


def name(base,n,i,s):
    return base/f"strong-anchor-{n}-{i}-{s}.json.gz"


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int)
    ap.add_argument("--seconds",type=int,default=8);ap.add_argument("--solver",choices=("scs","clarabel"),default="scs")
    ap.add_argument("--order",type=int,default=10);ap.add_argument("--sources",choices=("root","both"),default="root")
    ap.add_argument("--extra",action="store_true");ap.add_argument("--all",action="store_true");ap.add_argument("--complete",action="store_true")
    args=ap.parse_args();n=args.size;table=trees(n)
    base=Path(__file__).resolve().parents[1]/".desk"/"global";t=time.monotonic();g=Enclosure(n,2,60,30,60)
    ix=list(range(len(table))) if args.all or n!=10 else json.loads((base/"combined-ten.json").read_text())["remaining"]
    closed=[];openids=[];checked=0;direct=0
    for i in ix:
        if i<args.start or args.end is not None and i>=args.end:continue
        p=parents(table[i]);bad=[]
        for s in orbits(table[i],p):
            loc=name(base,n,i,s)
            if loc.exists() or not candidate(g,p,s):continue
            src=[0,s] if args.sources=="both" else [0]
            q=Physical(p,src,[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]])
            with redirect_stdout(io.StringIO()):
                st,cert=solve(q,args.order,args.seconds,args.solver)
            checked+=1
            if cert:
                record=dict(n=n,tree=i,anchor=s,sources=src,order=args.order,cert=cert)
                with gzip.open(loc,"wt",encoding="utf-8",compresslevel=5) as f:json.dump(record,f,separators=(",",":"))
                direct+=1
            else:
                bad.append((s,st))
                if not args.complete:break
        if bad:openids.append((i,bad))
        else:closed.append(i)
        if (len(closed)+len(openids))%10==0 or len(closed)+len(openids)==1:
            print("index",i,"covered",len(closed),"open",len(openids),"exact marked cases",direct,
                  "solves",checked,"seconds",round(time.monotonic()-t,1),flush=True)
    loc=base/f"strong-scan-{n}-{args.start}-{args.sources}-{args.solver}.json"
    loc.write_text(json.dumps(dict(closed=closed,open=openids,checked=checked,direct=direct)))
    print("covered",len(closed),"open",len(openids),"marked",direct,"solves",checked,
          "seconds",round(time.monotonic()-t,1),flush=True)
