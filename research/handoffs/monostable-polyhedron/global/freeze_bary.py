"""Retain each distinct integer tree certificate once for independent replay."""

import argparse
import gzip
import json
from pathlib import Path
import time
from barycenter import solve_key
from trees import origin_mixtures,parents,trees,trimmed


def scan(n,excluded):
    table={}
    for i in excluded:
        p=parents(trees(n)[i])
        children=tuple(j for j,a in enumerate(p) if a==0)
        for t in origin_mixtures(n):
            pp,mm,_=trimmed(p,t,children)
            mm=(*sorted(mm[:2]),mm[2])
            key=(pp,mm)
            if key not in table:
                cert=solve_key(pp,mm)
                assert cert is not None
                assert cert[0]>0
                table[key]=[[j,c] for j,c in enumerate(cert) if c]
    return [[p,t,w] for (p,t),w in sorted(table.items())]


if __name__=="__main__":
    base=Path(__file__).resolve().parents[1]/".desk"/"global"
    t=time.monotonic();n=10
    unresolved={z[0] for z in json.loads((base/"bary10.json").read_text())["unresolved"]}
    excluded=sorted(set(range(len(trees(n))))-unresolved)
    table=scan(n,excluded)
    path=base/"bary10-integers.json.gz"
    path.write_bytes(gzip.compress(json.dumps(dict(size=n,excluded=excluded,table=table),
                                        separators=(",",":")).encode(),mtime=0))
    print("tree types",len(excluded),"unique integer matrices",len(table),"compressed bytes",path.stat().st_size,
          "seconds",round(time.monotonic()-t,1))

