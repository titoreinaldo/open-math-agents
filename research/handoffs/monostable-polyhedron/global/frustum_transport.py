"""Couple all three- and four-dimensional marginal frusta on shared supporting planes."""
import argparse
from fractions import Fraction as F
import gzip
from itertools import combinations
import json
from math import gcd,lcm
from pathlib import Path
import time
from angular_transport import build,certify,np,sparse
from conditional_slacks import contacts
from frustum_law import walls,SCALE,floor,ceil
from grouped import GroupBounds
from lens_exact import Enclosure,Q,ceildiv
from marginal_order import lower_support
from trees import trees,parents


def program(V,s,stride=3,layout=None,parts=()):
    n,w=V[:,::stride].shape
    U=ceildiv(V[:,::stride]*1000,Q);opp=np.roll(U,w//2,axis=1);top=U.max(axis=0)
    if top.min()<=0:return None
    M,b,eq=build(V[:,::stride],s,"all",True,precision=1000)
    width=M.shape[1];onevec=[];rows=[];bs=[];eqs=[]
    def var():
        nonlocal width
        j=width;width+=1;return j
    def add(terms,y=0,equal=False):
        a={}
        for j,c in terms:a[j]=a.get(j,0)+int(c)
        rows.append({j:c for j,c in a.items() if c});bs.append(int(y));eqs.append(equal)
    H=list(range(n));S={(j,k):(1+k)*n+j for k in range(n) for j in range(n)}
    T=[var() for _ in range(n)];Y={}
    for i in range(n):
        for k in range(i,n):Y[i,k]=Y[k,i]=var()
    for j in range(n):
        bj=max(333,int((1000*np.maximum(0,-U[j])//top).max()))
        add([(T[j],4000)],1000+bj)
        for k in range(n):
            col=Y[j,k];add([(col,3)],1);add([(col,-5)],-4)
            for x,y,z,c in walls(4):
                add([(T[j],-SCALE*x),(col,-SCALE*y),(S[j,k],-SCALE*z)],-c)
        for x,y,z,c in walls(3):
            add([(T[j],-SCALE*x),(Y[j,j],-SCALE*y),(H[j],-SCALE*z)],-c)
    for j,l,h in parts:
        add([(T[j],l.denominator)],l.numerator);add([(T[j],-h.denominator)],-h.numerator)
    fac=contacts(U,opp,s);Z={};D={}
    probes=[((i,1),) for i in range(n)]+[((i,1),(k,sign)) for i,k in combinations(range(n),2) for sign in (-1,1)]
    for r in probes:
        c=sum(h for i,h in r);row=[(Y[i,k],2*a*h) for i,a in r for k,h in r]
        # Variance for the projection equals row-c^2.
        a=sum((-opp[i] if h==1 else -U[i]) for i,h in r)
        a0=F(max(0,int((1000*a//top).max())),1000)
        v=sum((-U[i] if h==1 else -opp[i]) for i,h in r)
        b0=F(max(0,int((1000*v//top).max())),1000)
        if len(r)==1:a0=max(a0,F(1));b0=max(b0,F(1,3))
        a0,b0=lower_support(a0,b0)
        minvar=(3*(a0*a0+b0*b0)-2*a0*b0)/40
        add([(i,100000*j) for i,j in row],floor(100000*(minvar+c*c)))
        if len(r)==2 and not any(i in (0,s) for i,h in r):continue
        sinks=[]
        for j in range(n):
            z=Z[j,r]=var();sinks.append(z)
            mu=[(H[j],c)]+[(S[j,i],-h) for i,h in r]
            for t in range(-10,11):
                add([(z,144),(H[j],t*t)]+[(v,-4*t*h) for v,h in mu])
            if not fac[j]:continue
            u=D[j,r]=var();sinks.append(u)
            # q is a contact in F_j. In isotropic coordinates of the uniform
            # polygon, its squared radius about its centroid is at most 8.
            # Use both the greatest known lower and least known upper score.
            low=-180;high=180
            for w,l,h in fac[j]:
                low=max(low,min((30*int(a[w]))//z0 for z0 in (l,h)))
                high=min(high,max(ceildiv(-30*int(v[w]),z0) for z0 in (l,h)))
            for t in range(-6,7):
                tt=low if t>=0 else high
                add([(u,8640),(H[j],30*t*t-2*t*tt)]+[(v,60*t*h) for v,h in mu])
        add([(i,5*v) for i,v in row]+[(ix,-108) for ix in sinks],5*c*c)
    if layout is not None:layout["cols"]=H,S,T,Y,Z,D
    ii=[];jj=[];data=[]
    for i,a in enumerate(rows):
        for k,c in a.items():ii.append(i);jj.append(k);data.append(c)
    bottom=sparse.csr_matrix((np.array(data,dtype=np.int64),(ii,jj)),shape=(len(rows),width))
    M=sparse.vstack([sparse.hstack([M,sparse.csr_matrix((M.shape[0],width-M.shape[1]),dtype=np.int64)]),bottom],format="csr")
    return M,np.r_[b,bs],np.r_[eq,eqs]


def control():
    from check_strong import reshetov,dot,cross,planar_hull,subtract
    P=reshetov();a0=P.polar;n=len(a0);rt=P.statuses().index("stable")
    order=[rt];par={rt:None};prev=[rt]
    while len(order)<n:
        nxt=[]
        for j in range(n):
            if j in order:continue
            i=max(prev,key=lambda t:dot(a0[t],a0[j]))
            if dot(a0[i],a0[j])>dot(a0[j],a0[j]):par[j]=i;nxt.append(j)
        assert nxt;prev=nxt;order+=nxt
    p=tuple(-1 if i==rt else order.index(par[i]) for i in order)
    a=[a0[i] for i in order];s=min(range(n),key=lambda j:dot(a[0],a[j]))
    gg=GroupBounds(Enclosure(n),p,s);V=gg.V[:,gg.open,:].max(axis=1)
    layout={};M,b,eq=program(V,s,5,layout);H,S,T,Y,Z,D=layout["cols"]
    vals=[F(0)]*M.shape[1];local=[];means=[]
    faces=[[subtract(v,P.centroid) for v in planar_hull(P.facets[t],a[j])] for j,t in enumerate(order)]
    for j,f in enumerate(faces):
        v=[F(0)]*n;y=[[F(0)]*n for _ in range(n)];mass=F(0)
        for l,r in zip(f[1:-1],f[2:]):
            w=abs(dot(f[0],cross(l,r)))/P.volume6;mass+=w
            verts=[[dot(t,x) for x in (f[0],l,r)] for t in a];su=list(map(sum,verts))
            for h in range(n):
                v[h]+=w*su[h]/3
                for k in range(h,n):
                    val=w*(su[h]*su[k]+dot(verts[h],verts[k]))/12
                    y[h][k]+=val
                    if h!=k:y[k][h]+=val
        means.append(v);local.append(y);vals[H[j]]=mass
        for h in range(n):vals[S[j,h]]=mass-v[h]
        vals[T[j]]=(1-min(dot(a[j],x) for face in faces for x in face))/4
    for (j,h),k in Y.items():vals[k]=(1+sum(y[j][h] for y in local)*F(3,5))/2
    for (j,r),z in Z.items():
        v=sum(t*means[j][i] for i,t in r);m=vals[H[j]]
        vals[z]=v*v/(36*m)
        if (j,r) in D:
            second=sum(t*h*local[j][i][k] for i,t in r for k,h in r)
            vals[D[j,r]]=(second-v*v/m)/36
    assert min(vals)>=0 and max(vals)<=1
    den=lcm(*(x.denominator for x in vals));vec=[int(x*den) for x in vals]
    for j,t in enumerate(b):
        a=sum(int(M.data[h])*vec[M.indices[h]] for h in range(M.indptr[j],M.indptr[j+1]))
        assert a>=int(t)*den and (not eq[j] or a==int(t)*den),(j,t)
    print("verified exact facet widths, masses and covariance in",len(b),"rows and",len(vals),"variables",flush=True)


def run(o):
    n=o.size;tab=trees(n);grid=Enclosure(n);base=Path(__file__).resolve().parents[1]/".desk"/"global"
    work=[(o.tree,[(o.anchor,None)])] if o.tree is not None else [(t,parts) for _,t,parts in
        json.loads((base/"rank-open-cases.json").read_text())[o.start:o.end]]
    tm=time.monotonic();done=[];count=0;attempts=0
    for t,marks in work:
        whole=True
        for s,_ in marks:
            if not whole and not o.full:break
            gg=GroupBounds(grid,parents(tab[t]),s);ids=gg.open
            if not ids:continue
            for bit in o.part:ids=gg.halves(ids)[int(bit)]
            todo=[(ids,o.part,0,())]
            while todo:
                ids,key,level,parts=todo.pop();V=gg.V[:,ids,:].max(axis=1)
                prob=program(V,s,o.stride,parts=parts)
                cert=certify(*prob) if prob is not None else True;attempts+=1
                if cert:
                    count+=1
                    if cert is not True:
                        f=base/f"frustum-{n}-{t}-{s}-{o.stride}-{key or 'all'}.json.gz"
                        rec=dict(cells=ids,parts=[(j,str(l),str(h)) for j,l,h in parts],cert=cert)
                        with gzip.open(f,"wt",encoding="utf-8") as file:json.dump(rec,file,separators=(",",":"))
                elif level<o.level and len(ids)>1:
                    todo.extend((v,key+str(k),level+1,parts) for k,v in enumerate(gg.halves(ids)))
                elif len(parts)<o.widths:
                    j=(0,s)[len(parts)];ends=[F(1,3),F(1,2),F(2,3),F(5,6),F(1)]
                    todo.extend((ids,key+chr(97+h),level,(*parts,(j,l,u))) for h,(l,u) in enumerate(zip(ends,ends[1:])))
                else:
                    whole=False
                    if not o.full:break
        if whole:done.append(t)
        print("tree",t,"whole",whole,"certified branches",count,"LPs",attempts,"seconds",round(time.monotonic()-tm,1),flush=True)
    print("complete tested trees",done,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--control",action="store_true")
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int)
    ap.add_argument("--anchor",type=int);ap.add_argument("--stride",type=int,default=4)
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int,default=15)
    ap.add_argument("--part",default="");ap.add_argument("--level",type=int,default=0)
    ap.add_argument("--widths",type=int,default=0);ap.add_argument("--full",action="store_true");o=ap.parse_args()
    if o.control:control()
    else:run(o)
