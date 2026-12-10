"""Branch on projection order with exact semidefinite infeasibility certificates."""

from functools import lru_cache
from itertools import combinations
from math import gcd
import argparse
import json
from pathlib import Path
import time

from conic import np, sparse, cb, triangle
from barycenter import exact_pd
from trees import depths, parents, trees
from scipy.optimize import linprog


def sym(a,b):
    return np.outer(a,b)+np.outer(b,a)


class Gram:
    def __init__(self,parent,policy="short"):
        self.p=tuple(parent)
        self.n=n=len(parent)
        self.I=e=np.eye(n,dtype=int)
        d=depths(parent)
        base=[]
        for i in range(1,n):base.append(sym(e[i],e[i])-sym(e[0],e[0]))
        for i in range(1,n):
            p=parent[i]
            base.append(sym(e[i],e[i]-e[p]))
            if policy=="max":
                for j in range(n):
                    if j!=p:base.append(sym(e[i],e[j]-e[p]))
                    base.append(sym(-e[i],3*e[p]+e[j]))
            else:
                for j in range(n):
                    if d[j]<d[i]-1:base.append(sym(e[i],e[j]-e[i]))
                    if d[j]==d[i]-1 and j!=p:base.append(sym(e[i],e[j]-e[p]))
        self.base=self.unique(base)
        self.states=0;self.proved=0;self.margin=-np.inf
        self.mix={}
        for i in range(n):
            J=[j for j in range(n) if j!=i]
            rows=[]
            for j,k in combinations(J,2):
                for l in J:
                    if l not in (j,k):rows.append(9*e[i]+10*(e[j]+e[k])+7*e[l])
            self.mix[i]=np.array(rows,dtype=int)

    def unique(self,matrices):
        rows={}
        for m in matrices:
            key=tuple(map(int,m[np.triu_indices(len(m))]))
            divisor=gcd(*key)
            if divisor: rows[tuple(v//divisor for v in key)]=m//divisor
        return list(rows.values())

    def conic(self,extra):
        mats=self.base+extra
        n=self.n; m=len(mats); lg=n*(n+1)//2
        scale=np.array([max(abs(x).max(),1) for x in mats])
        pack=np.column_stack([-triangle(b)/s for b,s in zip(mats,scale)]+[triangle(self.I)])
        gl=sparse.csc_matrix(np.r_[np.ones(m),0.][None,:])
        signs=sparse.hstack((-sparse.eye(m),sparse.csc_matrix((m,1))),format="csc")
        aa=sparse.vstack((gl,signs,sparse.csc_matrix(pack)),format="csc")
        opt=cb.DefaultSettings();opt.verbose=False;opt.max_threads=1
        opt.tol_gap_abs=opt.tol_gap_rel=opt.tol_feas=2.e-8
        sol=cb.DefaultSolver(sparse.csc_matrix((m+1,m+1)),np.r_[np.zeros(m),-1.],aa,
                            np.r_[1.,np.zeros(m+lg)],[cb.ZeroConeT(1),cb.NonnegativeConeT(m),
                                                     cb.PSDTriangleConeT(n)],opt).solve()
        if sol.x is None:raise ArithmeticError("solver supplied no proposal")
        margin=sol.x[-1]
        if margin>2.e-9:
            w=np.maximum(np.array(sol.x[:-1]),0.)/scale
            for power in (6,9,12):
                z=[round(float(t/w.max())*10**power) for t in w]
                if exact_pd(sum(c*a.astype(object) for c,a in zip(z,mats) if c)):
                    return [[i,v] for i,v in enumerate(z) if v],None,margin
        tri=np.array(sol.z[-lg:]);j,i=np.tril_indices(n)
        mat=np.zeros((n,n));mat[i,j]=tri/np.where(i==j,1.,2**.5);mat[j,i]=mat[i,j]
        return None,mat,margin

    def choose(self,X,banned):
        e=self.I;n=self.n
        options=[]
        for i in range(n):
            # For a fixed test vector w the capped convex hull must admit a
            # nonpositive vertex projection. Positive separation guides branching.
            G=self.mix[i]@X
            lp=linprog(np.r_[np.zeros(n),-1.],A_ub=np.c_[-G,np.ones(len(G))],
                       b_ub=np.zeros(len(G)),bounds=[(-1.,1.)]*n+[(None,None)],method="highs")
            if not lp.success:continue
            w=lp.x[:-1]
            for scale in (1,3,11,45):
                a=np.rint(scale*w/max(1e-12,abs(w).max())).astype(int)
                g=gcd(*map(int,a))
                if not g:continue
                a//=g
                key=(i,tuple(a))
                if key in banned:continue
                value=float(np.min(G@a))/max(.001,np.sqrt(max(0,a@X@a)))
                if value>1.e-6:options.append((value,-sum(abs(a)),i,tuple(map(int,a))))
        if not options:return None
        return max(options)[2:]

    def descend(self,extra,banned,limit,depth):
        self.states+=1
        c,X,m=self.conic(extra)
        if c is not None:
            self.proved+=1
            return {"dual":c}
        if depth==0 or self.states>=limit:return None
        split=self.choose(X,banned)
        if split is None:return None
        i,ww=split;w=np.array(ww);e=self.I
        used=banned|{(i,tuple(w))}
        candidates=[j for j in range(self.n) if j!=i]
        candidates.sort(key=lambda j:float(w@X[:,j]))
        parts={}
        for j in candidates:
            # j minimizes w.a_j over all non-i labels. The uncapped
            # consequence follows from any barycentric representation.
            add=[sym(w,e[i]+3*e[j])]
            add += [sym(w,e[j]-e[k]) for k in candidates if k!=j]
            key=self.descend(extra+add,used,limit,depth-1)
            if key is None:return None
            parts[str(j)]=key
        return {"source":i,"direction":list(ww),"children":parts}


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("index",type=int)
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--depth",type=int,default=4)
    ap.add_argument("--states",type=int,default=140)
    ap.add_argument("--policy",default="short")
    args=ap.parse_args();t=time.monotonic()
    p=parents(trees(args.size)[args.index]);g=Gram(p,args.policy)
    ans=g.descend([],set(),args.states,args.depth)
    print("tree",args.index,p,"covered",ans is not None,"states",g.states,"leaves",g.proved,
          "seconds",round(time.monotonic()-t,2),flush=True)
    if ans:
        path=Path(__file__).resolve().parents[1]/".desk"/"global"/f"gram-{args.size}-{args.policy}-{args.index}.json"
        path.write_text(json.dumps(ans))

