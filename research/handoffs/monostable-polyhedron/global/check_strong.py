"""Replay a facet-moment dual and check its geometric inequalities on a known solid."""

import argparse
from fractions import Fraction as F
import gzip
import json
from math import lcm,sqrt,acos,pi
from pathlib import Path
import sys
from lens_exact import Enclosure,Q
from slice_gram import arrays
from strong_moment import Physical,extra_box
from trees import trees,parents,depths

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from geometry import reshetov,dot,cross,planar_hull,subtract


def verify(q,cert,order):
    n=q.n;residual=[0]*q.width;rhs=0
    for row,w in cert["weights"]:
        assert q.hi[row] is not None or w>=0
        rhs+=q.lo[row]*w
        for i in range(q.matrix.indptr[row],q.matrix.indptr[row+1]):
            residual[int(q.matrix.indices[i])]+=int(q.matrix.data[i])*w
    data=iter(cert["factors"])
    split=[list(range(n))] if order>=n else [sorted({0,*range(i,min(n,i+order-1))}) for i in range(1,n,order-2)]
    for g,blocks in enumerate(q.psd):
        for ids in ([list(range(n))] if g==0 else split):
            L=next(data);assert len(L)==len(ids) and all(len(row)==len(ids) for row in L)
            # Expand each square separately, independently of the matrix
            # product used when the numerical multipliers were rounded.
            for col in zip(*L):
                vec=dict(zip(ids,col))
                for pos,(j,k) in enumerate(q.pair):
                    val=vec.get(j,0)*vec.get(k,0)*(1 if j==k else 2)
                    for c,b in blocks:residual[b*q.d+pos]+=c*val
    assert next(data,None) is None
    for (sz,forms),L in zip(getattr(q,"joint_cones",[]),cert.get("joint",[]),strict=True):
        assert len(L)==sz and all(len(row)==sz for row in L)
        for vector in zip(*L):
            c0=0
            for j,y in enumerate(vector):
                for i in range(j+1):
                    v=vector[i]*y*(1 if i==j else 2)
                    for k,a in forms[c0]:residual[k]+=v*a
                    c0+=1
    bounds=getattr(q,"column_bounds",[2]*q.width)
    gap=rhs-sum(bound*abs(x) for x,bound in zip(residual,bounds,strict=True))
    assert gap==cert["gap"] and gap>0
    return gap


def check_matrix_psd(matrix):
    a=[[F(x) for x in row] for row in matrix]
    while a:
        assert all(a[k][k]>=0 for k in range(len(a)))
        pos=next((k for k in range(len(a)) if a[k][k]),None)
        if pos is None:
            assert all(v==0 for row in a for v in row);return
        z=a[pos];ids=[k for k in range(len(a)) if k!=pos]
        a=[[a[i][j]-z[i]*z[j]/z[pos] for j in ids] for i in ids]


def control(quadratic=False,transverse=False,grouped=False,vertex=False,cov=False,double=False,mixed=False,flux=False):
    body=reshetov();a0=body.polar;n=len(a0);rt=body.statuses().index("stable")
    d={rt:0};parent={rt:-1};h=0
    while len(d)<n:
        prev=[j for j in d if d[j]==h];new={}
        for i in range(n):
            if i in d:continue
            j=max(prev,key=lambda k:dot(a0[i],a0[k]))
            if dot(a0[i],a0[j])>dot(a0[i],a0[i]):new[i]=j
        assert new
        h+=1
        for i,j in new.items():d[i]=h;parent[i]=j
    order=sorted(d,key=lambda i:(d[i],i));p=tuple(-1 if i==rt else order.index(parent[i]) for i in order)
    a=[a0[i] for i in order];norm=dot(a[0],a[0])
    X=[[dot(z,v)/norm for v in a] for z in a]
    s=min(range(n),key=lambda j:X[0][j]);r=sqrt(float(X[s][s]));theta=acos(float(X[0][s])/r)/pi
    grid=Enclosure(n,2,60,30,60);boxes,v=arrays(grid,p,s)
    bi=next(i for i,(l,h,rl,rh) in enumerate(boxes) if float(l)<=theta<=float(h) and rl/Q<=r<=rh/Q)
    more=extra_box(grid,p,s,bi,12)
    if grouped or mixed or flux:
        from grouped import GroupBounds
        gg=GroupBounds(grid,p,s);assert bi in gg.open
        more=gg.rows([bi],12)+gg.rows(gg.open,8)
    ctor=Physical
    if quadratic:
        from moments2 import Quadratic
        ctor=Quadratic
    if cov or double or mixed or flux:
        cov=True
        from covariance import Covariance
        ctor=Covariance
    args=(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+more)
    zz=[]
    if mixed or flux:
        from mixed_transport import MixedTransport,directions
        phys=MixedTransport(*args,s,directions(more,n,s),flux)
    elif vertex:
        from vertex_moments import VertexMoments
        original_vertices=sorted(body.vertices)
        vertices=[subtract(v,body.centroid) for v in original_vertices]
        facets=[tuple(i for i,j in enumerate(order) if v in body.facets[j]) for v in original_vertices]
        phys=VertexMoments(*args,facets)
    elif transverse:
        from transverse import Transverse
        normal=cross(a[0],a[s]);z=[dot(normal,v) for v in a]
        high=max(range(n),key=lambda j:abs(z[j]));zz=[v/z[high] for v in z]
        low=zz.index(min(zz))
        phys=Transverse(*args,s,high,low,[(j,1 if v>0 else -1) for j,v in enumerate(zz)])
    else:phys=ctor(*args,True) if double else ctor(*args)
    H=[];S=[];T=[];R=[]
    for t,i in enumerate(order):
        vv=[subtract(u,body.centroid) for u in planar_hull(body.facets[i],a[t])]
        b=vv[0];m=F(0);sx=[F(0)]*n;tx=[F(0)]*n;rr=[F(0)]*phys.d
        for c,d in zip(vv[1:-1],vv[2:]):
            w=abs(dot(b,cross(c,d)))/body.volume6;m+=3*w
            for k in range(n):
                u,v,z=(1-dot(a[k],point) for point in (b,c,d))
                sx[k]+=w*(u+v+z)
                tx[k]+=w*(u*u+v*v+z*z+u*v+v*z+z*u)/2
            if cov:
                projections=[tuple(dot(t,point) for point in (b,c,d)) for t in a]
                sums=list(map(sum,projections))
                for ix,(k,l) in enumerate(phys.pair):
                    rr[ix]+=w*(sums[k]*sums[l]+dot(projections[k],projections[l]))/4
        H.append(m);S.append(sx);T.append(tx)
        R.append(rr)
    factors=[F(1)]+H+[S[j][k] for k in phys.sources for j in range(n) if k!=j]
    if quadratic:factors+= [T[j][k] for k in phys.sources for j in range(n) if k!=j]
    assert all(sum(c*factors[j] for c,j in group)>=0 for group in phys.psd)
    xx=[X[i][j] for i,j in phys.pair];df=lcm(*(x.denominator for x in factors));dg=lcm(*(x.denominator for x in xx+zz))
    val=[int(h*df)*int(y*dg) for h in factors for y in xx];den=df*dg
    val+=[int(h*df)*int(y*dg) for h in factors for y in zz]
    if vertex:
        from vertex_moments import physical_columns
        vals=physical_columns(phys,factors,a,X,vertices)
        newden=lcm(den,*(v.denominator for v in vals))
        val=[v*(newden//den) for v in val]+[int(v*newden) for v in vals];den=newden
    if cov:
        extras={}
        for (f,k),col in phys.allS.items():
            if col is not None and col>=len(val):extras[col]=S[f][k]
        for k in range(phys.d):
            extras[phys.Y+k]=sum(r[k] for r in R)/5
            for f,t in enumerate(phys.TT):extras[t+k]=R[f][k]
            for b,t in enumerate(getattr(phys,"YB",[])):
                extras[t+k]=factors[b]*extras[phys.Y+k]
        for (t,j,k,l),col in getattr(phys,"mixcols",{}).items():
            u=H[j] if l<0 else H[j]-S[j][l] if k<0 else R[j][phys.at[k,l]]
            extras[col]=X[t][j]*u
        def exact_column(ix):
            return F(val[ix],den) if ix<len(val) else extras[ix]
        for col,(j,A,B,anchor,block) in getattr(phys,"positive_columns",{}).items():
            extras[col]=factors[block]*max(0,A*X[0][j]+B*X[anchor][j])
        if hasattr(phys,'frame_values'):
            extras.update(phys.frame_values(H,S,X,[extras[phys.Y+k] for k in range(phys.d)]))
        for (i,j),col in getattr(phys,"products",{}).items():
            value=exact_column(i)*exact_column(j)
            if col<len(val) or col in extras:assert exact_column(col)==value
            else:extras[col]=value
        vals=[extras[j] for j in range(len(val),phys.width)]
        newden=lcm(den,*(v.denominator for v in vals))
        val=[v*(newden//den) for v in val]+[int(v*newden) for v in vals];den=newden
        for sz,forms in phys.joint_cones:
            m=[[0]*sz for _ in range(sz)];ii=0
            for j in range(sz):
                for i in range(j+1):
                    m[i][j]=m[j][i]=sum(c*val[k] for k,c in forms[ii]);ii+=1
            check_matrix_psd(m)
    bounds=getattr(phys,"column_bounds",[2]*phys.width)
    assert all(abs(q)<=b*den for q,b in zip(val,bounds,strict=True))
    for j,lo in enumerate(phys.lo):
        A=phys.matrix
        v=sum(int(A.data[t])*val[int(A.indices[t])] for t in range(A.indptr[j],A.indptr[j+1]))
        assert v>=lo*den and (phys.hi[j] is None or v<=phys.hi[j]*den),(j,lo)
    return len(phys.lo),len(phys.psd),bi,s


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--control",action="store_true");ap.add_argument("--tree",type=int)
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--quadratic",action="store_true")
    ap.add_argument("--transverse",action="store_true");ap.add_argument("--grouped",action="store_true")
    ap.add_argument("--vertex",action="store_true");ap.add_argument("--cov",action="store_true");ap.add_argument("--double",action="store_true")
    ap.add_argument("--mixed",action="store_true");ap.add_argument("--flux",action="store_true");a=ap.parse_args()
    if a.control:print("physical rows, PSD factors, anchor cell and label",control(a.quadratic,a.transverse,a.grouped,a.vertex,a.cov,a.double,a.mixed,a.flux),flush=True)
    if a.tree is not None:
        n=a.size;p=parents(trees(n)[a.tree]);grid=Enclosure(n,2,60,30,60)
        seen=set();unresolved=set()
        from lens_marginals import margins
        from section_boxes import section_margins
        import numpy as np
        for s in range(1,n):
            if depths(p)[s]<4:continue
            boxes,v=arrays(grid,p,s);ix=np.flatnonzero(margins(v)<=0)
            if len(ix):ix=ix[section_margins(v[:,ix,:])<=0]
            unresolved.update((s,int(b)) for b in ix)
        for f in (root/".desk"/"global").glob(f"strong-sweep-{n}-{a.tree}-*.json.gz"):
            t=f.stem.split("-");probes=int(t[-3]);both=t[-2]=="both"
            proof=json.loads(gzip.decompress(f.read_bytes()))["proof"]
            for loc,cert in proof.items():
                s,b=map(int,loc.split(","))
                if (s,b) in seen:continue
                q=Physical(p,[0,s] if both else [0],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+extra_box(grid,p,s,b,probes))
                verify(q,cert,n);seen.add((s,b))
        print("tree",a.tree,"independent PSD certificates",len(seen),"remaining cells",sorted(unresolved-seen),flush=True)
