"""Screen remaining entire tree types by common angular inequalities on groups of cells."""

import argparse
from contextlib import redirect_stdout
import gzip
import io
import json
from pathlib import Path
import time
from grouped import GroupBounds
from lens_exact import Enclosure
from strong_moment import Physical,solve
from strong_scan import name,orbits
from trees import trees,parents


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int)
    ap.add_argument("--seconds",type=int,default=4);ap.add_argument("--levels",type=int,default=1)
    ap.add_argument("--probes",type=int,default=8);ap.add_argument("--both",action="store_true")
    ap.add_argument("--cov",action="store_true");opt=ap.parse_args();n=opt.size
    table=trees(n);grid=Enclosure(n);base=Path(__file__).resolve().parents[1]/".desk"/"global"
    prior=set(json.loads((base/"audit-strong-10-None.json").read_text())["confirmed"]) if n==10 else set()
    candidates=json.loads((base/"combined-ten.json").read_text())["remaining"] if n==10 else list(range(len(table)))
    made=0;closed=[];opened=[];t=time.monotonic();attempts=0
    for tree in candidates:
        if tree<opt.start or opt.end is not None and tree>=opt.end or tree in prior:continue
        p=parents(table[tree]);bad=False
        for s in orbits(table[tree],p):
            if name(base,n,tree,s).exists():continue
            g=GroupBounds(grid,p,s);need=set(g.open)
            for f in base.glob(f"group-{n}-{tree}-{s}-*.json.gz"):
                with gzip.open(f,"rt",encoding="utf-8") as file:v=json.load(file)
                need.difference_update(v["cells"])
            if not need:continue
            src=[0,s] if opt.both else [0];model=Physical
            if opt.cov:
                from covariance import Covariance
                model=Covariance
            todo=[(sorted(need),0,"s")]
            while todo:
                cells,lev,key=todo.pop();more=[[(-1,0,0),(-3,0,s)]]+g.rows(cells,opt.probes)
                q=model(p,src,[([-1]+[0]*(n-1),s)],more)
                with redirect_stdout(io.StringIO()):st,cert=solve(q,n,opt.seconds,"scs")
                attempts+=1
                if cert:
                    rec=dict(n=n,tree=tree,anchor=s,sources=src,order=n,probes=opt.probes,quadratic=False,
                             covariance=opt.cov,cells=cells,cert=cert)
                    f=base/f"group-{n}-{tree}-{s}-{opt.probes}-scan-{src}-{opt.cov}-{min(cells)}-{len(cells)}-{key}.json.gz"
                    with gzip.open(f,"wt",encoding="utf-8",compresslevel=5) as file:json.dump(rec,file,separators=(",",":"))
                    made+=1
                elif lev<opt.levels and len(cells)>1:
                    for j,half in enumerate(g.halves(cells)):todo.append((half,lev+1,key+str(j)))
                else:bad=True;break
            if bad:break
        if bad:opened.append(tree)
        else:closed.append(tree)
        if (len(opened)+len(closed))%5==0 or len(opened)+len(closed)==1:print("tree",tree,
            "new whole trees",len(closed),"open",len(opened),"duals",made,"solves",attempts,
            "seconds",round(time.monotonic()-t,1),flush=True)
    f=base/f"group-scan-{n}-{opt.start}-{opt.end}-{opt.cov}.json"
    f.write_text(json.dumps(dict(closed=closed,open=opened,duals=made)))
    print("new entire trees",len(closed),"remaining in chunk",len(opened),"exact marked batches",made,flush=True)
