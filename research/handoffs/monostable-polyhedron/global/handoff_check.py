"""Verify the stored frontier accounting and reconstruct each rational witness."""
from fractions import Fraction
import gzip
import json
from pathlib import Path
import sys

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from geometry import Solid
from trees import trees

data=root/".desk"/"global"
def load(name):
    with (gzip.open(data/name,"rt",encoding="utf-8") if name.endswith(".gz") else (data/name).open(encoding="utf-8")) as f:
        return json.load(f)

def run():
    universe=set(range(len(trees(10))))
    base1=set(load("bary10-integers.json.gz")["excluded"])
    base2=set(load("lens-exact-10-2-60-30-60-0.json")["excluded"])
    initial=set(load("combined-ten.json")["remaining"])
    extra=set(load("audit-strong-10-None.json")["confirmed"])
    frontier={tree for _,tree,_ in load("rank-open-cases.json")}
    assert universe-(base1|base2)==initial
    assert extra<=initial and initial-extra==frontier
    assert (len(universe),len(base1|base2),len(extra),len(frontier))==(719,508,59,152)
    print("Stored tree coverage: 508 baseline, 59 additional, 152 open, 719 total.")
    paths=sorted(data.glob("witness-*.json"));assert paths
    for p in paths:
        doc=json.loads(p.read_text());a=[tuple(map(Fraction,v)) for v in doc["planes"]]
        body=Solid([(n,1) for n in a]);status=body.statuses()
        assert len(a)==doc["faces"] and status.count("stable")==1 and "boundary" not in status and status[doc["stable"]]=="stable"
        print(p.name,"strictly monostable with",len(a),"faces")

if __name__=="__main__":run()

