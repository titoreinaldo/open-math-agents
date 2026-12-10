"""Sparse outer relaxation of centroid and ray-hit identities for a whole blocker tree."""

from itertools import combinations
from math import gcd
from pathlib import Path
import sys

from conic import np, sparse
from scipy.optimize._highspy import _core as hs


class Lift:
    def __init__(self, parent, sources=(0,), extra=(), cap=(10,9)):
        self.parent = tuple(parent)
        self.n = n = len(parent)
        self.sources = tuple(sorted(set(sources)))
        self.pair = [(i,j) for i in range(n) for j in range(i,n)]
        self.at = {(i,j):k for k,(i,j) in enumerate(self.pair)}
        self.at.update({(j,i):k for k,(i,j) in enumerate(self.pair)})
        self.d = d = len(self.pair)
        self.labels = [("G",)]+[("H",j) for j in range(n)]+[
            ("S",j,k) for k in self.sources for j in range(n) if k!=j]
        self.blocks = {k:i for i,k in enumerate(self.labels)}
        self.width = len(self.labels)*d
        self.ii=[];self.jj=[];self.values=[];self.lo=[];self.hi=[]
        self.normalization=None
        self.psd=[]
        self.cuts=[]
        self.blockvecs=set()
        self.cap=cap

        def form(*terms):
            entries={}
            for c,i,j in terms:
                v=self.at[i,j]; entries[v]=entries.get(v,0)+c
            return self.clean(entries)
        self.form=form
        from trees import depths
        depth=depths(parent)
        shortest=getattr(self,"policy","max")=="short"
        self.known_rays=[]
        cmp=set()
        for i in range(n):
            p=0 if i==0 else parent[i]
            cmp.add(form((1,0,0),(-1,i,i)))
            forced=i==0 or not shortest or depth.count(depth[i])==1
            if forced:self.known_rays.append((i,p))
            cmp.add(form((1,i,p),(-1,i,i)))
            for j in range(n):
                if forced or depth[j]==depth[i]-1:
                    cmp.add(form((1,i,p),(-1,i,j)))
                if shortest and depth[j]<depth[i]-1:
                    cmp.add(form((1,i,i),(-1,i,j)))
                if forced:cmp.add(form((3,i,p),(1,i,j)))
        for row in extra: cmp.add(form(*row))
        cmp.discard(())
        self.comparisons=sorted(cmp)
        one=[(1,0)]
        self.normalization=self.add({self.at[0,0]:1},1,1)
        cnum,cden=cap
        self.H=[self.blocks[("H",j)] for j in range(n)]
        self.S={k:[self.blocks.get(("S",j,k)) for j in range(n)] for k in self.sources}
        groups=[one]
        for h in self.H:
            groups.extend([[(1,h)],[(3,0),(-4,h)]])
        for s in self.S.values():
            for j,v in enumerate(s):
                if v is not None:
                    groups.extend([[(1,v)],[(cnum,0),(-cden,v)],[(4,self.H[j]),(-1,v)]])
        self.groups=groups
        for blk in groups:
            self.psd.append(blk)
            for row in self.comparisons:
                self.tensor(blk,row)
            for i in range(n):
                self.tensor(blk,form((1,i,i)))
            # Cauchy Schwarz with integer directions as an initial outer cone.
            for i,j in combinations(range(n),2):
                for sign in (-2,2):
                    self.tensor(blk,form((1,i,i),(1,j,j),(sign,i,j)))
        self.mass(self.H,None)
        for k,s in self.S.items():
            self.mass(s,k)
            for i,p in self.known_rays:
                h=self.H[p]; v=s[p]; ip=self.at[i,p]; ik=self.at[i,k]
                # In a planar facet the mean of a nonnegative affine function
                # is at least one third of its value at any point in the facet.
                self.terms([(3,v,ip),(-1,h,ip),(1,h,ik)])
                self.terms([(9,h,ip),(-1,h,ik),(-3,v,ip)])
        self.array()

    @staticmethod
    def clean(entries):
        nonzero=[(i,v) for i,v in sorted(entries.items()) if v]
        g=gcd(*(v for i,v in nonzero)) if nonzero else 1
        return tuple((i,v//g) for i,v in nonzero)

    def add(self, row, lo=0, hi=None):
        index=len(self.lo)
        for j,c in row.items():
            if c:
                self.ii.append(index);self.jj.append(j);self.values.append(c)
        self.lo.append(lo);self.hi.append(hi)
        return index

    def tensor(self, blocks, row):
        return self.add({s*self.d+k: c*v for c,s in blocks for k,v in row})

    def terms(self, items, equal=False):
        row={}
        for c,b,i in items:
            if b is not None:
                key=b*self.d+i
                row[key]=row.get(key,0)+c
        return self.add(row,0,0 if equal else None)

    def mass(self,blocks,k):
        for i in range(self.d):
            self.terms([(-3,0,i)]+[(1,b,i) for b in blocks],True)
        for i in range(self.n):
            terms=[(1,b,self.at[j,i]) for j,b in enumerate(blocks)]
            if k is not None: terms.append((1,0,self.at[k,i]))
            self.terms(terms,True)

    def array(self):
        self.matrix=sparse.csr_matrix((np.array(self.values,dtype=np.int64),
                                     (self.ii,self.jj)),shape=(len(self.lo),self.width))

    def setup(self):
        h=hs._Highs();h.setOptionValue("output_flag",False);h.setOptionValue("threads",1)
        h.setOptionValue("primal_feasibility_tolerance",1e-8)
        h.setOptionValue("dual_feasibility_tolerance",1e-8)
        h.setOptionValue("solver","simplex")
        # Every handled component is bounded by 2 from the scale and the cap.
        n=self.width
        bounds=getattr(self,"column_bounds",[2]*n)
        h.addCols(n,[0.]*n,[-x for x in bounds],bounds,0,[0]*(n+1),[],[])
        m=self.matrix
        h.addRows(m.shape[0],self.lo,[hs.kHighsInf if x is None else x for x in self.hi],
                  m.nnz,m.indptr.astype(np.int32),m.indices.astype(np.int32),m.data.astype(float))
        return h

    def separate(self,x,scale=200,limit=35):
        n=self.n; vec=x.reshape(-1,self.d)
        maps=np.zeros((len(vec),n,n));i,j=np.triu_indices(n)
        maps[:,i,j]=vec;maps[:,j,i]=vec
        new=[]
        for g,blocks in enumerate(self.psd):
            a=sum(c*maps[b] for c,b in blocks)
            ev,eig=np.linalg.eigh(a)
            for k,val in enumerate(ev):
                if val>=-2e-6:break
                v=np.rint(scale*eig[:,k]).astype(int)
                if next(z for z in v if z)!=abs(next(z for z in v if z)):v=-v
                v=v//gcd(*map(int,v))
                if v@a@v < -1e-7*sum(v*v):
                    key=(g,*map(int,v))
                    if key not in self.blockvecs:
                        new.append((val/(sum(abs(c) for c,b in blocks)),key))
        return [v for _,v in sorted(new)[:limit]]

    def append_cuts(self,h,cuts):
        for key in cuts:
            self.blockvecs.add(key)
            g,*v=key
            form=[(k,v[i]*v[j]*(1 if i==j else 2)) for k,(i,j) in enumerate(self.pair) if v[i]*v[j]]
            index=self.tensor(self.psd[g],form)
            row={b*self.d+i:c*z for c,b in self.psd[g] for i,z in form}
            mx=max(map(abs,row.values()))
            h.addRow(0,hs.kHighsInf,len(row),list(row),[x/mx for x in row.values()])
            self.cuts.append((index,key,mx))

    def dual_certificate(self,h):
        status,exists,ray=h.getDualRay()
        if not exists:return None
        y=np.asarray(ray).copy()
        for index,key,mx in self.cuts:y[index]/=mx
        y[np.array([z is None for z in self.hi])]=np.maximum(0,y[np.array([z is None for z in self.hi])])
        self.array()
        for power in (8,11,14,17,20):
            fac=10**power/max(abs(y))
            w=[round(float(t*fac)) for t in y]
            gap=w[self.normalization]
            if gap<=0:continue
            residual=[0]*self.width
            for i,z in enumerate(w):
                if z:
                    a,b=self.matrix.indptr[i:i+2]
                    for j,c in zip(self.matrix.indices[a:b],self.matrix.data[a:b]):
                        residual[j]+=z*int(c)
            bounds=getattr(self,"column_bounds",[2]*self.width)
            error=sum(int(v)*abs(q) for v,q in zip(bounds,residual))
            if gap>error:
                return {"weights":[[i,z] for i,z in enumerate(w) if z],
                        "cuts":[[row,list(key)] for row,key,mx in self.cuts],
                        "gap":gap-error}
        return None

    def run(self,rounds=15):
        h=self.setup();last=None
        for it in range(rounds+1):
            h.run();status=h.getModelStatus()
            if status==hs.HighsModelStatus.kInfeasible:
                cert=self.dual_certificate(h)
                return ("exact" if cert else "unverified",cert,it)
            if status!=hs.HighsModelStatus.kOptimal:return (str(status),None,it)
            last=np.asarray(h.getSolution().col_value)
            new=self.separate(last)
            if not new or it==rounds:return ("outer",last,it)
            self.append_cuts(h,new)


if __name__=="__main__":
    import argparse,time,json
    from trees import parents,trees
    ap=argparse.ArgumentParser()
    ap.add_argument("index",type=int)
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--sources",type=int,nargs="*",default=[0])
    ap.add_argument("--rounds",type=int,default=12)
    args=ap.parse_args(); t0=time.monotonic()
    parent=parents(trees(args.size)[args.index])
    prob=Lift(parent,args.sources)
    print("parent",parent,"vars",prob.width,"rows",len(prob.lo),flush=True)
    s,c,i=prob.run(args.rounds)
    print(s,i,"cuts",len(prob.cuts),"seconds",time.monotonic()-t0,flush=True)
    if s=="exact":print("dual rows",len(c["weights"]),"gap",c["gap"])
    if s=="outer":
        print("root row",np.round(c[:args.size],5))
