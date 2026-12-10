"""Couple the physical Gram matrix, volume covariance, and moments of every facet."""

import argparse
import gzip
import json
from pathlib import Path
import time
from joint_cones import storecone
from strong_moment import Physical,solve
from trees import trees,parents
from grouped import GroupBounds
from lens_exact import Enclosure


class Covariance(Physical):
    def __init__(self,parent,src,rays,extra,double=False):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;self.base_group_count=len(self.psd);self.joint_cones=[]
        self.column_bounds=[2]*self.width
        one=self.at[0,0];H=[b*d+one for b in self.H]
        def grow(bound,width=1):
            i=self.width;self.width+=width;self.column_bounds.extend([bound]*width);return i
        def direct(terms,eq=False):
            acc={}
            for idx,c in terms:
                if idx is not None:acc[idx]=acc.get(idx,0)+c
            self.add(acc,0,0 if eq else None)
        def scalar(v):return None if v is None else d*v+one
        S=self.allS={}
        for j in range(n):
            for k in range(n):
                if j==k:S[j,k]=None
                elif k in self.S:S[j,k]=scalar(self.S[k][j])
                else:
                    u=S[j,k]=grow(2);direct([(u,1)]);direct([(one,10),(u,-9)])
                    direct([(H[j],4),(u,-1)])
        for k in range(n):direct([(one,-3)]+[(S[j,k],1) for j in range(n)],True)
        y=self.Y=grow(1,d);self.TT=[]
        # With root norm one, the unit ball lies inside P. In each direction
        # width(P)^2 <=40 Var(P), hence I <=10 Sigma.
        storecone(self,list(range(n)),lambda i,j:[(y+self.at[i,j],10),(self.at[i,j],-1)])
        for i,j in self.pair:
            ix=y+self.at[i,j]
            direct([(ix,3),(one,1)]);direct([(one,3),(ix,-5)])
            if i==j:direct([(ix,15),(one,-1)])
        for j in range(n):
            t=grow(7,d);self.TT.append(t)
            for k in range(n):
                direct([(t+self.at[k,j],1),(H[j],-1),(S[j,k],1)],True)
                # Four-dimensional affine-height cone bound from the nine-face argument.
                direct([(one,5),(S[j,k],-4),(y+self.at[j,k],-5)])
            def pos(h,i):
                if h==-1 and i==-1:return [(H[j],1)]
                if h==-1:return [(k,c) for k,c in ((H[j],1),(S[j,i],-1)) if k is not None]
                return [(t+self.at[h,i],1)]
            storecone(self,[-1,*range(n)],pos)
        for ix in range(d):direct([(t+ix,1) for t in self.TT]+[(y+ix,-5)],True)
        known=[([int(j==i) for j in range(n)],p0) for i,p0 in self.known_rays]+list(rays)
        for coeff,own in known:
            if sum(abs(v) for v in coeff)!=1:continue
            D=[(self.at[i,own],v) for i,v in enumerate(coeff) if v]
            def bound(h,i):
                if h==-1 and i==-1:return [(k,15*c) for k,c in D]
                if h==-1:return [(self.at[j,i],v) for j,v in enumerate(coeff) if v]
                return [(y+self.at[h,i],1)]
            storecone(self,[-1,*range(n)],bound)
        # On the root facet, the normalized root foot is known explicitly.
        # A polygon has maximal squared Mahalanobis radius 8 about its area centroid.
        # Use the conditional covariance bound in every direction simultaneously.
        h=H[0];b=self.H[0];t=self.TT[0]
        def rootface(i,j):
            if i<0 and j<0:
                return [] if i!=j else [(h,1 if i==-2 else 8)]
            if i==-2:return [(v,c) for v,c in ((h,1),(S[0,j],-1)) if v is not None]
            if i==-1:return [(v,c) for v,c in ((b*d+self.at[0,j],1),(h,-1),(S[0,j],1)) if v is not None]
            return [(t+self.at[i,j],1)]
        storecone(self,[-2,-1,*range(n)],rootface)
        if double:
            # Y is a second Gram matrix on the same list of physical normals.
            # It obeys the same force transports, and every nonnegative wall
            # factor preserves the metric comparison 10Y >= X.
            bases=[y]+[grow(1,d) for _ in self.labels[1:]]
            self.YB=bases
            for group in self.psd[1:]:
                def metric(i,j):
                    k=self.at[i,j]
                    return [(bases[b]+k,10*v) for v,b in group]+[(b*d+k,-v) for v,b in group]
                storecone(self,list(range(n)),metric)
            for group in self.psd:
                v0=[(b*d+one,c) for c,b in group]
                for i,j in self.pair:
                    k=self.at[i,j]
                    direct([(ix,c*3) for ix,c in v0]+[(bases[b]+k,-5*c) for c,b in group])
                    direct(v0+[(bases[b]+k,3*c) for c,b in group])
                    if i==j:direct([(ix,-c) for ix,c in v0]+[(bases[b]+k,15*c) for c,b in group])
            for blocks,k in [(self.H,None),*[(col,src) for src,col in self.S.items()]]:
                for ix in range(d):
                    direct([(y+ix,-3)]+[(bases[b]+ix,1) for b in blocks if b is not None],True)
                for i in range(n):
                    line=[(bases[b]+self.at[i,j],1) for j,b in enumerate(blocks) if b is not None]
                    if k is not None:line.append((y+self.at[i,k],1))
                    direct(line,True)
            # In isotropic coordinates sum H_j b_j (facet centroid_j)^T = I.
            # Cauchy and the boundary second moment 5I give this trace lower bound.
            direct([(bases[b]+self.at[j,j],5) for j,b in enumerate(self.H)]+[(one,-3)])
        self.array()


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--source",type=int,nargs="+",default=[0])
    ap.add_argument("--seconds",type=int,default=15);ap.add_argument("--part",type=str)
    ap.add_argument("--probes",type=int,default=8);ap.add_argument("--double",action="store_true");o=ap.parse_args();n=o.size;s=o.anchor
    p=parents(trees(n)[o.tree]);extra=[[(-1,0,0),(-3,0,s)]]
    if o.part is not None:
        g=GroupBounds(Enclosure(n),p,s);cells=g.open
        for c in o.part:cells=g.halves(cells)[int(c)]
        extra+=g.rows(cells,o.probes)
    q=Covariance(p,o.source,[([-1]+[0]*(n-1),s)],extra,o.double)
    start=time.monotonic();st,cert=solve(q,n,o.seconds,"scs")
    print("tree",o.tree,"mark",s,"status",st,"exact gap",cert["gap"] if cert else None,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if cert:
        from check_strong import verify,root
        print("replayed integer gap",verify(q,cert,n),flush=True)
        with gzip.open(root/".desk"/"global"/f"cov-{n}-{o.tree}-{s}-{o.part}-{o.source}-{o.double}.json.gz","wt",encoding="utf-8") as file:
            json.dump(cert,file)
