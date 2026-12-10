"""Bounded flux across triangular walls separating the cones to adjacent facets."""

from itertools import combinations
import argparse
from pathlib import Path
import sys
import time

from conic import np
from face_ranges import FaceRays
from trees import trees,parents


class EdgeForces(FaceRays):
    def __init__(self,parent,sources=(0,),rays=(),extra=(),edge_signs=(),edges=None,soc=1,policy="max"):
        n=len(parent)
        self.policy=policy
        extra=list(extra)
        for j,l,v,sign in edge_signs:
            extra.append([(sign*c,h,l) for h,c in enumerate(v) if c]+[
                          (-sign*c,h,j) for h,c in enumerate(v) if c])
        super().__init__(parent,sources,rays,extra)
        self.old_width=self.width
        self.column_bounds=[2]*self.width
        self.edges=list(combinations(range(n),2)) if edges is None else list(edges)
        pairs=self.edges
        self.U={};self.V={}
        def addvec(bound):
            a=self.width;self.width+=n;self.column_bounds.extend([bound]*n)
            return list(range(a,a+n))
        for j,l in pairs:
            self.U[j,l]=addvec(3)
            for k in self.sources:
                if k not in (j,l):self.V[j,l,k]=addvec(12)
        def row(terms,equal=False):
            acc={}
            for c,i in terms:
                if i is not None:acc[i]=acc.get(i,0)+int(c)
            return self.add(acc,0,0 if equal else None)
        def gramkey(b,i,j):
            return None if b is None else b*self.d+self.at[i,j]
        self.force_row=row
        self.E=np.eye(n,dtype=int)
        for j in range(n):
            for t in range(n):
                base=[(2,gramkey(self.H[j],t,j))]
                for a,b in pairs:
                    if j in (a,b):base.append((1 if j==a else -1,self.U[a,b][t]))
                row(base,True)
                for k in self.sources:
                    base=[(3,gramkey(self.S[k][j],t,j)),(-1,gramkey(self.H[j],t,j)),
                          (1,gramkey(self.H[j],t,k))]
                    for a,b in pairs:
                        vs=self.V.get((a,b,k))
                        if vs is not None and j in (a,b):base.append((1 if j==a else -1,vs[t]))
                    row(base,True)
        known=[(self.E[i],p) for i,p in self.known_rays]+list(rays)
        desc=[]
        for i in range(n):
            seen=set();j=i
            while j>=0:seen.add(j);j=parent[j]
            desc.append(seen)
        for j,l in pairs:
            U=self.U[j,l]
            groups=[([(1,U)],3)]
            for k in self.sources:
                V=self.V.get((j,l,k))
                if V is not None:groups.extend([([(1,V)],12),([(4,U),(-1,V)],12)])
            dirs=[self.E[l]-self.E[j]]
            if j in desc[l]:dirs.append(-self.E[l]-self.E[j])
            elif l in desc[j]:dirs.append(self.E[l]+self.E[j])
            for v,win in known:
                if win==j:dirs.append(-np.asarray(v))
                if win==l:dirs.append(np.asarray(v))
            for a,b,v,sg in edge_signs:
                if (a,b)==(j,l):dirs.append(sg*np.array(v))
            for terms,bound in groups:
                for v in dirs:row([(scale*c,vec[h]) for scale,vec in terms for h,c in enumerate(v) if c])
                if soc:
                    probes=[*self.E,self.E[l]-self.E[j]]
                    for v in probes:
                        gram=[(int(c*d*(1 if i==k else 2)),self.at[i,k]) for i,c in enumerate(v) if c
                              for k,d in enumerate(v) if d and k>=i]
                        for p,q in ((1,2),(1,1)):
                            for sign in (-1,1):
                                row([(bound*q*q*c,key) for c,key in gram]+[(bound*p*p,self.at[0,0])]+[
                                     (2*sign*p*q*scale*c,vec[h]) for scale,vec in terms for h,c in enumerate(v) if c])
        self.array()

    def lift_bounded(self,pairs):
        """For each distinct pair, assume a proved integer upper bound on its edge coefficient."""
        n=self.n;d=self.d;n0=self.width
        def block(bound):
            b=self.width;self.width+=d;self.column_bounds.extend([bound]*d);return b
        def lift(rows,comparisons):
            for form in comparisons:
                self.force_row([(c*v,b+k) for c,b in rows for k,v in form])
        xy=[]
        for i in range(n):
            xy.append(((self.at[i,i],1),))
            for j in range(i+1,n):
                for sign in (-2,2):xy.append(((self.at[i,i],1),(self.at[j,j],1),(self.at[i,j],sign)))
        rows=self.comparisons+xy
        for j,l,C in pairs:
            B=block(C);U=self.U[j,l]
            lift([(1,B)],rows);lift([(C,0),(-1,B)],rows)
            for i in range(n):
                self.force_row([(1,U[i]),(-1,B+self.at[i,l]),(1,B+self.at[i,j])],True)
            for k in self.sources:
                V=self.V.get((j,l,k))
                if V is None:continue
                F=block(4*C)
                lift([(1,F)],rows);lift([(4,B),(-1,F)],rows)
                for i in range(n):
                    self.force_row([(1,V[i]),(-1,F+self.at[i,l]),(1,F+self.at[i,j])],True)
        self.array()
        return self.width-n0

    def separate(self,x,scale=200,limit=35):
        return super().separate(x[:self.old_width],scale,limit)

    def inconsistent(self,x):
        p=x[:self.d]
        best=[]
        for j,l in self.edges:
            u=x[self.U[j,l]];delta=np.array([p[self.at[i,l]]-p[self.at[i,j]] for i in range(self.n)])
            if np.linalg.norm(delta)<1.e-9 or np.linalg.norm(u)<1.e-9:continue
            for z in [u,*[x[v] for (a,b,k),v in self.V.items() if (a,b)==(j,l)]]:
                if np.linalg.norm(z)<1.e-9:continue
                bis=delta/np.linalg.norm(delta)-z/np.linalg.norm(z)
                for scale in (1,3,9):
                    if np.max(abs(bis))<1.e-5:continue
                    v=np.rint(scale*bis/max(abs(bis))).astype(int)
                    a=float(delta@v);b=float(z@v)
                    score=min(a,-b)/(1+np.linalg.norm(v))
                    if score>1.e-6:best.append((score,j,l,v.tolist()))
        return max(best,default=None)


def control():
    from fractions import Fraction as F
    from math import lcm
    root=Path(__file__).resolve().parents[1];sys.path.insert(0,str(root))
    from geometry import dot,cross,subtract,reshetov,planar_hull
    body=reshetov();r=body.statuses().index("stable")
    perm=[r]+[i for i in range(len(body.polar)) if i!=r]
    facets=[body.facets[i] for i in perm];a=[body.polar[i] for i in perm];n=len(a)
    A=dot(a[0],a[0])
    x=[[dot(z,v)/A for v in a] for z in a]
    parent=tuple([-1]+[max(range(n),key=lambda j:x[i][j]) for i in range(1,n)])
    H=[];S=[]
    for j in range(n):
        face=[subtract(pt,body.centroid) for pt in planar_hull(facets[j],a[j])]
        m=F(0);sx=[F(0)]*n;b=face[0]
        for c,d in zip(face[1:-1],face[2:]):
            w=abs(dot(b,cross(c,d)))/body.volume6;m+=3*w
            for i in range(n):sx[i]+=w*(3-dot(a[i],b)-dot(a[i],c)-dot(a[i],d))
        H.append(m);S.append(sx)
    w=[0]*n;w[0]=-1;j=min(range(n),key=lambda j:x[0][j])
    p=EdgeForces(parent,(0,4),[(w,j)],soc=1)
    factors=[F(1)]+H+[S[j][k] for k in p.sources for j in range(n) if k!=j]
    xx=[x[i][j] for i,j in p.pair]
    vals=[z*v for z in factors for v in xx]+[F(0)]*(p.width-p.old_width)
    for j,l in p.edges:
        edge=facets[j]&facets[l]
        if len(edge)!=2:continue
        v,b=tuple(edge);dir=cross(a[j],a[l]);i=next(i for i,t in enumerate(dir) if t)
        G=abs((v[i]-b[i])/dir[i])*6/body.volume6
        m=tuple((u+v)/2-g for u,v,g in zip(v,b,body.centroid))
        U=[G*(x[t][l]-x[t][j]) for t in range(n)]
        for idx,z in zip(p.U[j,l],U):vals[idx]=z
        for k in p.sources:
            vect=p.V.get((j,l,k))
            if vect:
                sk=1-dot(a[k],m)
                for idx,z in zip(vect,U):vals[idx]=sk*z
    den=lcm(*(q.denominator for q in vals))
    vv=[int(v*den) for v in vals]
    assert all(abs(z)<=bnd*den for z,bnd in zip(vv,p.column_bounds))
    for i,lo in enumerate(p.lo):
        a,b=p.matrix.indptr[i:i+2]
        row=sum(int(c)*vv[int(j)] for j,c in zip(p.matrix.indices[a:b],p.matrix.data[a:b]))
        assert row>=lo*den and (p.hi[i] is None or row<=p.hi[i]*den),(i,row)
    return len(p.lo),p.width


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--control",action="store_true")
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--index",type=int,default=718)
    ap.add_argument("--minroot",type=int,default=9)
    ap.add_argument("--sources",type=int,nargs="+",default=[0])
    ap.add_argument("--rounds",type=int,default=1)
    ap.add_argument("--soc",type=int,default=1)
    ap.add_argument("--bounded",action="store_true")
    ap.add_argument("--policy",default="max",choices=("max","short"))
    a=ap.parse_args()
    if a.control:print("verified exact edge-flux rows and columns",control(),flush=True)
    else:
        n=a.size;p=parents(trees(n)[a.index]);v=[-1]+[0]*(n-1)
        t=time.monotonic();q=EdgeForces(p,a.sources,[(v,a.minroot)],[[(-1,0,0),(-3,0,a.minroot)]],soc=a.soc,policy=a.policy)
        if a.bounded:
            from trees import depths
            dep=depths(p)
            # At depths 1,2,3 the opposite root projection is at most 0,1/8,1/4.
            bounds={0:3,1:9,2:15,3:36}
            paircaps=[(*sorted((j,a.minroot)),bounds[h]) for j,h in enumerate(dep) if h in bounds and j!=a.minroot]
            q.lift_bounded(paircaps)
        print("rows",len(q.lo),"variables",q.width,flush=True)
        s,c,it=q.run(a.rounds)
        print(s,it,"seconds",round(time.monotonic()-t,1),flush=True)
        if s=="outer":print("separating force direction",q.inconsistent(c),flush=True)

