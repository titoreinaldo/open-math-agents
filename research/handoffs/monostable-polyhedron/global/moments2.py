"""Lift squared affine slacks into the full blocker-tree Gram relaxation."""

import argparse
from itertools import combinations
import time
from strong_moment import Physical,solve,extra_box
from lens_exact import Enclosure
from trees import depths,parents,trees


class Quadratic(Physical):
    def __init__(self,parent,src,rays,extra,level=1):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;self.base_group_count=len(self.psd)
        self.column_bounds=[2]*self.width
        def block():
            idx=self.width//d;self.width+=d;self.column_bounds.extend([3]*d);return idx
        def collect(it):
            xs={}
            for c,k in it:
                if k is not None:xs[k]=xs.get(k,0)+c
            return [(c,k) for k,c in xs.items() if c]
        def group(arg,lift=0):
            seq=collect(arg)
            if not seq:return
            self.psd.append(seq)
            if lift:
                for row in self.comparisons:self.tensor(seq,row)
            else:self.tensor(seq,((self.at[0,0],1),))
        self.T={}
        ds=depths(parent);desc=[{i} for i in range(n)]
        for i in range(n-1,0,-1):desc[parent[i]].update(desc[i])
        adj=set()
        for i in range(1,n):
            if all(j in desc[i] or j==parent[i] or ds[j]<ds[i]-1 for j in range(n)):
                adj.add((i,parent[i]));adj.add((parent[i],i))
        known=[([int(t==i) for t in range(n)],p) for i,p in self.known_rays]+list(rays)
        for k in self.sources:
            S=self.S[k];T=[block() if j!=k else None for j in range(n)]
            self.T[k]=T
            allT=[(1,z) for z in T if z is not None]
            group([(3,z) for _,z in allT]+[(-10,0)])
            group([(6,0)]+[(-1,z) for _,z in allT])
            for i in range(n):
                self.terms([(1,z,self.at[i,j]) for j,z in enumerate(T)]+[(2,0,self.at[i,k])],True)
            for j in range(n):
                if j==k:continue
                v=T[j];s=S[j];h=self.H[j]
                group([(1,v)],1)
                group([(4,s),(-1,v)],1)
                group([(31,z) for _,z in allT]+[(62,0),(-100,v)],int(level>=2))
                for num,den in ((1,2),(1,1),(3,2),(2,1),(3,1)):
                    fc=[(den*den,v),(-2*den*num,s),(num*num,h)]
                    group(fc)
                    if level>=2 or (num,den)==(1,1):
                        # The signed wall bound for f=den*s_k-num.
                        # sum_j H_j E_j f^2 + 2(den-num)^2
                        # equals den^2 M + (5*num^2 - 10*den*num + 2*den^2).
                        group([(21*den*den,z) for _,z in allT]+[
                            (21*(5*num*num-10*den*num+2*den*den),0)]+[(-50*c,b) for c,b in fc])
                    if (j,k) in adj:
                        group([(2*den*den,v),(-3*den*num,s),(num*num,h)])
                        self.terms([(8,h,self.at[0,0]),(-3,s,self.at[0,0])])
            for coeff,j in known:
                v=T[j];s=S[j];h=self.H[j]
                for num,den in ((0,1),(1,2),(1,1),(2,1),(3,1),(4,1)):
                    # Apex value den*s_k(x)-num at the hit point x.
                    # In dimension two, divergence against x-v has
                    # nonnegative boundary flux for (s_k-r)^2.
                    terms=[];vol=[]
                    for i,c in enumerate(coeff):
                        if not c:continue
                        ij=self.at[i,j];ik=self.at[i,k]
                        terms.extend([(2*den*den*c,v,ij),(-(3*den*num+den*den)*c,s,ij),
                                      (den*den*c,s,ik),((num*num+den*num)*c,h,ij),(-den*num*c,h,ik)])
                        vol.extend([(den*den*c,Tb,ij) for _,Tb in allT])
                        vol.extend([((3*num*num-6*den*num)*c,0,ij),((2*den*den-2*den*num)*c,0,ik)])
                    self.terms(terms);self.terms(vol)
        self.array()


if __name__=="__main__":
    import json
    from pathlib import Path
    ap=argparse.ArgumentParser();ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--tree",type=int,default=718);ap.add_argument("--anchor",type=int,default=9)
    ap.add_argument("--source",type=int,nargs="+",default=[0]);ap.add_argument("--box",type=int)
    ap.add_argument("--probes",type=int,default=4);ap.add_argument("--order",type=int,default=10)
    ap.add_argument("--seconds",type=int,default=30);ap.add_argument("--level",type=int,default=1)
    ap.add_argument("--solver",choices=("clarabel","scs"),default="scs");args=ap.parse_args()
    n=args.size;p=parents(trees(n)[args.tree]);s=args.anchor;t=time.monotonic();extra=[[(-1,0,0),(-3,0,s)]]
    if args.box is not None:extra+=extra_box(Enclosure(n,2,60,30,60),p,s,args.box,args.probes)
    q=Quadratic(p,args.source,[([-1]+[0]*(n-1),s)],extra,args.level)
    status,cert=solve(q,args.order,args.seconds,args.solver)
    print("tree",args.tree,"status",status,"exact gap",cert["gap"] if cert else None,
          "seconds",round(time.monotonic()-t,1),flush=True)
    if cert:
        loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"moments2-{n}-{args.tree}-{s}-{args.box}-{args.source}-{args.level}.json"
        loc.write_text(json.dumps(cert))
