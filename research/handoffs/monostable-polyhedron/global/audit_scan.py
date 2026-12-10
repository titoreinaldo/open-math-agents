"""Rebuild marked-tree automorphisms and independently replay closed ten-facet cases."""

import argparse
import gzip
import json
from pathlib import Path
import time
import numpy as np
from check_strong import verify
from lens_exact import Enclosure
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays
from strong_moment import Physical
from trees import depths,parents,trees


def canonical(p,mark):
    childcodes=[[] for _ in p]
    for j in reversed(range(len(p))):
        code=("!" if j==mark else "[")+"".join(sorted(childcodes[j]))+"]"
        if j:childcodes[p[j]].append(code)
    return code


def run(n,limit):
    loc=Path(__file__).resolve().parents[1]/".desk"/"global"
    table=trees(n)
    candidates={i:[] for i in json.loads((loc/"combined-ten.json").read_text())["remaining"]} if n==10 else {i:[] for i in range(len(table))}
    for path in sorted(loc.glob(f"strong-anchor-{n}-*-*.json.gz")):
        _,_,_,i,s=path.name.split("-")
        candidates[int(i)].append((int(s.split(".")[0]),path))
    grid=Enclosure(n,2,60,30,60)
    covered=[];records=0;directonly=0;start=time.monotonic()
    for i,paths in sorted(candidates.items()):
        if not paths or limit is not None and i>=limit:continue
        p=parents(table[i]);h=depths(p);ok=set();required=[]
        for s,path in paths:
            with gzip.open(path,"rt",encoding="utf-8") as f:proof=json.load(f)
            assert (proof["n"],proof["tree"],proof["anchor"])==(n,i,s)
            assert set(proof["sources"])<=set(range(n))
            q=Physical(p,proof["sources"],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]])
            verify(q,proof["cert"],proof["order"])
            ok.add(canonical(p,s));records+=1
        for s in range(1,n):
            if h[s]<4 or canonical(p,s) in ok:continue
            boxes,v=arrays(grid,p,s)
            if not boxes:continue
            keep=np.flatnonzero(margins(v)<=0)
            if len(keep) and (section_margins(v[:,keep,:])<=0).any():required.append(s)
        if not required:
            covered.append(i)
            directonly+=int(all(h[s]<4 or canonical(p,s) in ok for s in range(1,n)))
        if records//20!=(records-len(paths))//20:
            print("certificates",records,"trees covered",len(covered),"latest",i,flush=True)
    out=dict(confirmed=covered,records=records,without_lens=directonly)
    (loc/f"audit-strong-{n}-{limit}.json").write_text(json.dumps(out))
    print("verified",records,"marked certificates and",len(covered),"whole trees;",directonly,
          "without angular boxes. Seconds",round(time.monotonic()-start,1),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--end",type=int)
    opt=ap.parse_args();run(opt.size,opt.end)
