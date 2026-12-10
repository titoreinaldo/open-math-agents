"""Use the two supporting rays transverse to the root and a far-side normal."""

import argparse
import gzip
import json
from pathlib import Path
import time
from strong_moment import Physical,solve
from trees import trees,parents
from grouped import GroupBounds
from lens_exact import Enclosure


class Transverse(Physical):
    def __init__(self,parent,src,rays,extra,s,high,low=None,signs=()):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;B=self.width//d
        self.base_group_count=len(self.psd);off=self.width
        Z=lambda b,i:off+n*b+i
        self.width+=B*n
        self.column_bounds=[2]*self.width
        self.z_offset=off
        def direct(terms,eq=False):
            acc={}
            for c,i in terms:
                if i is not None:acc[i]=acc.get(i,0)+c
            self.add(acc,0,0 if eq else None)
        def axis(blk,vals,eq=False):
            direct([(c*k,Z(b,i) if i is not None else b*d+self.at[0,0]) for c,b in blk if b is not None for k,i in vals],eq)
        for b in range(B):
            axis([(1,b)],[(1,0)],True);axis([(1,b)],[(1,s)],True)
            axis([(1,b)],[(1,high),(-1,None)],True)
        cmp=[]
        for i in range(n):
            cmp.extend([[(1,None),(-1,i)],[(1,None),(1,i)]])
            if low is not None:
                cmp.extend([[(1,i),(-1,low)],[(-3,low),(-1,i)]])
        cmp.extend([[(v,i)] for i,v in signs])
        for g in self.psd:
            for expr in cmp:axis(g,expr)
        for blocks,k in [(self.H,None),*[(col,src) for src,col in self.S.items()]]:
            for i in range(n):axis([(1,b) for b in blocks if b is not None]+[(-3,0)],[(1,i)],True)
            vec=[(1,Z(b,j)) for j,b in enumerate(blocks) if b is not None]
            if k is not None:vec.append((1,Z(0,k)))
            direct(vec,True)
        for f,sign in [(high,1)]+([] if low is None else [(low,-1)]):
            for k,col in self.S.items():
                # The transverse primal ray is at z=1/z_f in the scaled chart.
                # At that point s_k=1-z_k/z_f. For the nonnegative slacks
                # s_k and 4-s_k, the facet expectation is at least one third
                # of the point value. Clear the signed denominator.
                v=col[f];h=self.H[f]
                items=[] if v is None else [(3*sign,Z(v,f))]
                direct(items+[(-sign,Z(h,f)),(sign,Z(h,k))])
                items=[] if v is None else [(-3*sign,Z(v,f))]
                direct(items+[(9*sign,Z(h,f)),(-sign,Z(h,k))])
        self.array()


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--high",type=int,default=4);ap.add_argument("--low",type=int)
    ap.add_argument("--seconds",type=int,default=15);ap.add_argument("--source",type=int,nargs="+",default=[0,9])
    ap.add_argument("--cell",type=int);ap.add_argument("--part",type=str);ap.add_argument("--probes",type=int,default=8)
    opt=ap.parse_args();n=opt.size;s=opt.anchor;p=parents(trees(n)[opt.tree])
    more=[[(-1,0,0),(-3,0,s)]]
    if opt.cell is not None or opt.part is not None:
        g=GroupBounds(Enclosure(n),p,s);group=g.open
        for c in opt.part or "":group=g.halves(group)[int(c)]
        if opt.cell is not None:group=[opt.cell]
        more+=g.rows(group,opt.probes)
    t=time.monotonic();q=Transverse(p,opt.source,[([-1]+[0]*(n-1),s)],more,s,opt.high,opt.low)
    st,cert=solve(q,n,opt.seconds,"scs")
    print("tree",opt.tree,"transverse",opt.high,opt.low,"status",st,"exact gap",
          cert["gap"] if cert else None,"seconds",round(time.monotonic()-t,1),flush=True)
    if cert:
        from check_strong import verify
        print("replayed exact gap",verify(q,cert,n),flush=True)
        loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"transverse-{n}-{opt.tree}-{s}-{opt.high}-{opt.low}-{opt.cell}-{opt.part}-{opt.source}.json.gz"
        with gzip.open(loc,"wt",encoding="utf-8") as f:json.dump(cert,f)
