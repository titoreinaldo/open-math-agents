"""Include the incidence data and vertex slacks of the physical polyhedron."""

import argparse
from itertools import combinations
import time
from strong_moment import Physical,solve
from trees import trees,parents
from polytypes import decode,maps


class VertexMoments(Physical):
    def __init__(self,parent,src,rays,extra,vertices):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;B=self.width//d;self.base_group_count=len(self.psd)
        self.vert=[tuple(f) for f in vertices];self.vertex_cols={}
        self.column_bounds=[2]*self.width
        self.ray_cols=[]
        def direct(terms,eq=False):
            accum={}
            for c,i in terms:
                if i is not None:accum[i]=accum.get(i,0)+c
            self.add(accum,0,0 if eq else None)
        def allocate(bound):
            idx=self.width;self.column_bounds.append(bound);self.width+=1;return idx
        def scalar(b):return None if b is None else d*b+self.at[0,0]
        for f,inc in enumerate(self.vert):
            Z={}
            for b in range(B):
                for k in range(n):
                    if k not in inc:Z[b,k]=allocate(4 if b==0 else 5)
            self.vertex_cols[f]=Z
            for k in range(n):
                if k in inc:continue
                for group in self.psd:
                    ss=[(v,Z[b,k]) for v,b in group]
                    direct(ss);direct([(4*v,scalar(b)) for v,b in group]+[(-v,z) for v,z in ss])
            for blocks,k in [(self.H,None),*[(col,src) for src,col in self.S.items()]]:
                for i in range(n):
                    if i not in inc:
                        direct([(1,Z[b,i]) for b in blocks if b is not None]+[(-3,Z[0,i])],True)
                terms=[(1,Z[b,j]) for j,b in enumerate(blocks) if b is not None and j not in inc]
                if k is None:terms.append((-3,scalar(0)))
                else:terms.extend([(-4,scalar(0)),(1,Z.get((0,k)))])
                direct(terms,True)
            for j in inc:
                h=self.H[j]
                for k,col in self.S.items():
                    v=col[j];direct([(3,scalar(v)),(-1,Z.get((h,k)))])
                    direct([(-3,scalar(v)),(8,scalar(h)),(1,Z.get((h,k)))])
        for j in range(n):
            inc=[f for f,face in enumerate(self.vert) if j in face]
            if len(inc)<3:continue
            h=self.H[j]
            for k,col in self.S.items():
                # Triangulate a facet using only its extreme vertices. Each
                # occurrence of a corner gets one third of the triangle area.
                data=[(1,self.vertex_cols[f].get((h,k))) for f in inc]
                direct(data+[(-3,scalar(col[j]))],len(inc)==3)
                if len(inc)>3:
                    direct([(-c,z) for c,z in data]+[(4*len(inc)-12,scalar(h)),(3,scalar(col[j]))])
        known=[([int(j==i) for j in range(n)],p) for i,p in self.known_rays]+list(rays)
        for coeff,j in known:
            if sum(abs(v) for v in coeff)!=1:continue
            inc=[f for f,face in enumerate(self.vert) if j in face]
            # Only a complete list of the facet's vertices may be used here.
            if len(inc)<3:continue
            rows={f:allocate(1) for f in inc}
            D=[(c,self.at[i,j]) for i,c in enumerate(coeff) if c]
            direct([(1,v) for v in rows.values()]+[(-a,k) for a,k in D],True)
            comp={}
            for f,m in rows.items():
                direct([(1,m)])
                for k in range(n):
                    z=self.vertex_cols[f].get((0,k))
                    if z is None:continue
                    W=comp[f,k]=allocate(4)
                    direct([(1,W)]);direct([(4,m),(-1,W)]);direct([(1,z),(-1,W)])
                    direct([(1,W),(-1,z),(-4,m),(4,scalar(0))])
            for k in range(n):
                direct([(1,comp.get((f,k))) for f in inc]+[(-a,b) for a,b in D]+[
                       (c,self.at[i,k]) for i,c in enumerate(coeff) if c],True)
            self.ray_cols.append((coeff,j,rows,comp))
        self.array()


def hamiltonian(adj):
    n=len(adj)
    def extend(path,seen):
        if len(path)==n:yield tuple(path);return
        for k in adj[path[-1]]:
            if k not in seen:yield from extend(path+[k],seen|{k})
    for i in range(n):yield from extend([i],{i})


def physical_columns(q,factors,a,x,vertices):
    """Direct rational construction of all additional verifier coordinates."""
    from fractions import Fraction as F
    from geometry import dot,subtract
    from lift_regions import det
    col={};n=q.n
    slack=[[1-dot(v,h) for h in a] for v in vertices]
    for f,atoms in q.vertex_cols.items():
        for (b,k),ix in atoms.items():col[ix]=factors[b]*slack[f][k]
    for coeff,j,lam,prod in q.ray_cols:
        w=tuple(sum(c*a[i][t] for i,c in enumerate(coeff)) for t in range(3))
        scale=dot(w,a[j]);pt=tuple(v/scale for v in w);D=scale/dot(a[0],a[0])
        dims=[k for k in range(3) if k!=max(range(3),key=lambda xx:abs(a[j][xx]))]
        proj=lambda v:(v[dims[0]],v[dims[1]])
        for s,t,u in combinations(lam,3):
            A=proj(subtract(vertices[t],vertices[s]));B=proj(subtract(vertices[u],vertices[s]))
            V=proj(subtract(pt,vertices[s]));d=det(A,B)
            if not d:continue
            z=det(V,B)/d;y=det(A,V)/d
            if min(z,y,1-z-y)>=0:
                weights={s:1-z-y,t:z,u:y};break
        else:raise ArithmeticError("ray is not in the physical facet")
        for f,ix in lam.items():col[ix]=D*weights.get(f,F(0))
        for (f,k),ix in prod.items():col[ix]=col[lam[f]]*slack[f][k]
    return [col[i] for i in range(q.d*len(factors),q.width)]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--map",type=int,default=0)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--source",type=int,nargs="+",default=[0])
    ap.add_argument("--seconds",type=int,default=15);ap.add_argument("--path",type=int,default=0)
    o=ap.parse_args();n=o.size;s=o.anchor;adj,fc=decode(maps(n)[o.map],n)
    from itertools import islice
    seq=next(islice(hamiltonian(adj),o.path,None),None)
    if seq is None:print("no such Hamiltonian path",flush=True);raise SystemExit
    p=tuple(range(-1,n-1));fac=[tuple(seq.index(i) for i in f) for f in fc]
    q=VertexMoments(p,o.source,[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]],fac)
    t=time.monotonic();st,cert=solve(q,n,o.seconds,"scs")
    print("map",o.map,"path",seq,"status",st,"exact gap",cert["gap"] if cert else None,
          "seconds",round(time.monotonic()-t,1),flush=True)
    if cert:
        import gzip,json
        from check_strong import verify,root
        print("replayed integer gap",verify(q,cert,n),flush=True)
        with gzip.open(root/".desk"/"global"/f"vertex-{n}-{o.map}-{o.path}-{s}-{o.source}.json.gz","wt",encoding="utf-8") as file:
            json.dump(cert,file)
