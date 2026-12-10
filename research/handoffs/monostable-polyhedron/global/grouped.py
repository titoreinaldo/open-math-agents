"""Use angular support polygons to certify unions of polar-anchor cells."""

import argparse
from contextlib import redirect_stdout
from functools import lru_cache
import gzip
import io
import json
from math import atan2,pi
from pathlib import Path
import time
import numpy as np
from lens_exact import Enclosure,Q,ceildiv
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays,bounded,box_params
from strong_moment import Physical,solve
from trees import trees,parents


class GroupBounds:
    def __init__(self,grid,p,s):
        self.n=len(p);self.s=s
        self.box,self.V=arrays(grid,p,s)
        self.par=[box_params(b) for b in self.box]
        self.C=[int(x) for x in grid.clo];self.S=[int(x) for x in grid.slo]
        self.W=len(self.C)
        err=(grid.chi-grid.clo)+(grid.shi-grid.slo)
        self.V=self.V+err[None,None,:]
        keep=np.flatnonzero(margins(self.V-err[None,None,:])<=0)
        if len(keep):
            keep=keep[section_margins(self.V[:,keep,:]-err[None,None,:])<=0]
        self.open=[int(v) for v in keep]

    @lru_cache(maxsize=24000)
    def bracket(self,x,y):
        if not (x or y):return 0,0,0,1
        C=self.C;S=self.S;W=self.W
        t=int((atan2(y,x)+pi)*W/(2*pi))%W
        for i in (t,(t-1)%W,(t+1)%W,*range(W)):
            j=(i+1)%W;u=x*S[j]-y*C[j];v=y*C[i]-x*S[i]
            if u>=0 and v>=0:
                den=C[i]*S[j]-C[j]*S[i];assert den>0
                return i,u,v,den
        raise ArithmeticError("direction fan failed to enclose a corner")

    def rows(self,cells,probes):
        s=self.s;n=self.n
        X=(min(self.par[b][0][0] for b in cells),max(self.par[b][0][1] for b in cells))
        Y=(min(self.par[b][1][0] for b in cells),max(self.par[b][1][1] for b in cells))
        D=(min(self.par[b][2][0] for b in cells),max(self.par[b][2][1] for b in cells))
        rows=[[(-int(X[0]),0,0),(Q,0,s)],[(int(X[1]),0,0),(-Q,0,s)],
              [(-int(D[0]),0,0),(Q,s,s)],[(int(D[1]),0,0),(-Q,s,s)]]
        basis={(1,0),(-1,0),(0,1),(0,-1)}
        xc=sum(X)/(2*Q);yc=sum(Y)/(2*Q)
        for idx in range(0,self.W,max(1,self.W//probes)):
            if yc<.015:continue
            B=round(20*self.S[idx]/(Q*yc));A=round(20*self.C[idx]/Q-B*xc)
            if A or B:basis.add((A,B))
        for A,B in sorted(basis):
            upper=[-10**30]*n
            for b in cells:
                Xb,Yb,Db=self.par[b]
                for x in set(A*Q+t for t in bounded(Xb,B)):
                    for y in set(bounded(Yb,B)):
                        i,u,v,den=self.bracket(x,y)
                        j=(i+1)%self.W
                        for k in range(n):
                            # The rounded normal is within its two coordinate
                            # error intervals. |a_k| <= 1 bounds the cost.
                            h=ceildiv(1000*(u*int(self.V[k,b,i])+v*int(self.V[k,b,j])),den*Q)
                            upper[k]=max(upper[k],h)
            rows.extend([[(h,0,0),(-1000*A,0,k),(-1000*B,s,k)] for k,h in enumerate(upper)])
        return rows

    def halves(self,cells):
        def coords(k):
            l,h,rl,rh=self.box[k]
            return (int(180*l),rl)
        pts=[coords(k) for k in cells]
        ar=max(t[0] for t in pts)-min(t[0] for t in pts)
        rr=max(t[1] for t in pts)-min(t[1] for t in pts)
        dim=int(60*rr>Q*ar)
        a=sorted(cells,key=lambda k:coords(k)[dim])
        m=len(a)//2
        return a[:m],a[m:]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--seconds",type=int,default=8)
    ap.add_argument("--probes",type=int,default=8);ap.add_argument("--levels",type=int,default=2)
    ap.add_argument("--source",type=int,nargs="+",default=[0]);ap.add_argument("--quadratic",action="store_true")
    ap.add_argument("--part",type=str,default="");opt=ap.parse_args()
    n=opt.size;s=opt.anchor;p=parents(trees(n)[opt.tree])
    model=Physical
    if opt.quadratic:
        from moments2 import Quadratic
        model=Quadratic
    start=time.monotonic();g=GroupBounds(Enclosure(n,2,60,30,60),p,s)
    base=Path(__file__).resolve().parents[1]/".desk"/"global"
    saved=0
    def recurse(cells,depth,key):
        global saved
        if not cells:return
        if len(key)<len(opt.part) and len(cells)>1:
            sub=g.halves(cells);idx=int(opt.part[len(key)])
            recurse(sub[idx],depth,key+str(idx));return
        extra=[[(-1,0,0),(-3,0,s)]]+g.rows(cells,opt.probes)
        q=model(p,opt.source,[([-1]+[0]*(n-1),s)],extra)
        with redirect_stdout(io.StringIO()):
            st,cert=solve(q,n,opt.seconds,"scs")
        print("part",key or "all","cells",len(cells),"certified",bool(cert),st,"time",round(time.monotonic()-start,1),flush=True)
        if cert:
            record=dict(n=n,tree=opt.tree,anchor=s,sources=opt.source,order=n,probes=opt.probes,
                        quadratic=opt.quadratic,cells=cells,cert=cert)
            loc=base/f"group-{n}-{opt.tree}-{s}-{opt.probes}-{'q' if opt.quadratic else 'p'}-{opt.source}-{key}.json.gz"
            with gzip.open(loc,"wt",encoding="utf-8") as f:json.dump(record,f,separators=(",",":"))
            saved+=len(cells)
        elif depth and len(cells)>1:
            for i,sub in enumerate(g.halves(cells)):recurse(sub,depth-1,key+str(i))
    recurse(g.open,opt.levels,"")
    print("cells",len(g.open),"verified by new duals",saved,flush=True)
