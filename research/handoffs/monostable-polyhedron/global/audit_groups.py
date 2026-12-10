"""Rebuild angular support rows for all saved batches of a marked tree."""

import argparse
import gzip
import json
from check_strong import verify,root
from grouped import GroupBounds
from lens_exact import Enclosure
from moments2 import Quadratic
from strong_moment import Physical
from trees import trees,parents


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);o=ap.parse_args();n=o.size;s=o.anchor
    p=parents(trees(n)[o.tree]);g=GroupBounds(Enclosure(n),p,s);seen=set();count=0
    for path in (root/".desk"/"global").glob(f"group-{n}-{o.tree}-{s}-*.json.gz"):
        with gzip.open(path,"rt",encoding="utf-8") as file:v=json.load(file)
        assert (n,o.tree,s)==(v["n"],v["tree"],v["anchor"])
        cells=v["cells"];assert set(cells)<=set(g.open)
        cls=Quadratic if v["quadratic"] else Physical
        if v.get("covariance"):
            from covariance import Covariance
            cls=Covariance
        q=cls(p,v["sources"],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+g.rows(cells,v["probes"]))
        verify(q,v["cert"],v["order"]);seen.update(cells);count+=1
    print("tree",o.tree,"mark",s,"replayed exact duals",count,"covered",len(seen),"of",len(g.open),
          "unresolved",len(set(g.open)-seen),flush=True)
