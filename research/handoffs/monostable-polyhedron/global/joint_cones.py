"""Sum-of-squares coupling for facet slacks and for the vector flux at an edge."""

import argparse
import gzip
import json
from pathlib import Path
import time
from edge_forces import EdgeForces
from moments2 import Quadratic
from strong_moment import solve
from trees import trees,parents


def storecone(q,ids,fn):
    q.joint_cones.append((len(ids),[fn(i,j) for k,j in enumerate(ids) for i in ids[:k+1]]))


class JointSquare(Quadratic):
    def __init__(self,parent,src,rays,extra,level=1,full=False):
        super().__init__(parent,src,rays,extra,level)
        self.joint_cones=[];n=self.n;d=self.d
        win=[b for a,b in rays]
        for k in self.sources:
            for f in range(n):
                if f==k:continue
                col=[self.H[f],self.S[k][f],self.T[k][f]]
                def pair(t,u):
                    i,p=t;j,q=u
                    return [(col[p+q]*d+self.at[i,j],1)]
                ids=range(n) if full else sorted({0,k,f,max(0,parent[f]),*win})
                storecone(self,[(i,v) for v in (0,1) for i in ids],pair)
            # Integrate the same square on the full boundary using sum H=sum S=3.
            ids=range(n)
            def combined(t,u):
                i,p=t;j,q=u;ix=self.at[i,j]
                if p+q<2:return [(ix,3)]
                return [(b*d+ix,1) for b in self.T[k] if b is not None]
            storecone(self,[(i,v) for v in (0,1) for i in ids],combined)


class JointEdges(EdgeForces):
    def __init__(self,parent,src,rays,extra,full=False):
        super().__init__(parent,src,rays,extra,policy="short",soc=1)
        self.joint_cones=[];n=self.n
        for j,l in self.edges:
            U=self.U[j,l]
            groups=[([(1,U)],3)]
            for k in self.sources:
                v=self.V.get((j,l,k))
                if v is not None:groups.extend([([(1,v)],12),([(4,U),(-1,v)],12)])
            for terms,cap in groups:
                def entry(h,i):
                    if h==-1 and i==-1:return [(self.at[0,0],cap*cap)]
                    if h==-1:return [(vec[i],c) for c,vec in terms]
                    return [(self.at[h,i],1)]
                ids=list(range(n)) if full else sorted({0,j,l,*self.sources,*(b for a,b in rays)})
                storecone(self,[-1]+ids,entry)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--source",type=int,nargs="+",default=[0])
    ap.add_argument("--model",choices=("square","edge"),default="square")
    ap.add_argument("--seconds",type=int,default=30);ap.add_argument("--order",type=int,default=10)
    ap.add_argument("--full",action="store_true");opt=ap.parse_args()
    n=opt.size;s=opt.anchor;p=parents(trees(n)[opt.tree])
    cls=JointSquare if opt.model=="square" else JointEdges
    t=time.monotonic();q=cls(p,opt.source,[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]],full=opt.full)
    st,cert=solve(q,opt.order,opt.seconds,"scs")
    print(opt.model,"status",st,"exact gap",cert["gap"] if cert else None,"seconds",round(time.monotonic()-t,1),flush=True)
    if cert:
        from check_strong import verify
        print("replayed integer gap",verify(q,cert,opt.order),flush=True)
        base=Path(__file__).resolve().parents[1]/".desk"/"global"
        with gzip.open(base/f"coupled-{opt.model}-{n}-{opt.tree}-{s}-{opt.source}-{opt.full}.json.gz","wt",encoding="utf-8") as f:json.dump(cert,f)
