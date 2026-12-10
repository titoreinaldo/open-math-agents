"""Use positive-semidefinite facet moment matrices without polyhedral approximation."""

import argparse
from math import gcd,isqrt
import time
from conic import cb,np,sparse
from face_ranges import FaceRays
from lens_exact import Enclosure,Q,ceildiv
from slice_gram import arrays,box_params,bounded
from trees import trees,parents


def extra_box(grid,p,s,k,nprobes):
    n=len(p);boxes,v=arrays(grid,p,s)
    X,Y,D=box_params(boxes[k]);M=100
    rows=[[(int(-X[0]),0,0),(Q,0,s)],[(int(X[1]),0,0),(-Q,0,s)],
          [(int(-D[0]),0,0),(Q,s,s)],[(int(D[1]),0,0),(-Q,s,s)]]
    xc=sum(X)/(2*Q);yc=sum(Y)/(2*Q)
    if not nprobes:return rows
    for w in range(0,len(grid.chi),max(1,len(grid.chi)//nprobes)):
        ca=float(grid.chi[w]+grid.clo[w])/(2*Q);si=float(grid.shi[w]+grid.slo[w])/(2*Q)
        if abs(yc)<.01 and abs(si)>.1:continue
        B=round(M*si/max(.0001,yc));A=round(M*ca-B*xc)
        ux=bounded(X,B);uy=bounded(Y,B)
        dx=max(abs(A*Q+ux[0]-M*int(grid.chi[w])),abs(A*Q+ux[1]-M*int(grid.clo[w])))
        dy=max(abs(uy[0]-M*int(grid.shi[w])),abs(uy[1]-M*int(grid.slo[w])))
        for i in range(n):
            # Round the valid upper bound outward to units of one thousandth.
            upper=ceildiv(int(v[i,k,w])*M+dx+dy,Q//1000)
            rows.append([(upper,0,0),(-1000*A,0,i),(-1000*B,s,i)])
    return rows


class Physical(FaceRays):
    policy="short"


def solve(q,order,seconds,solver="clarabel",witness_sink=None):
    d=q.d;n=q.n;groups=q.psd
    skip=set()
    start=1;nc=len(q.comparisons)
    for group in groups[:getattr(q,"base_group_count",len(groups))]:
        # Diagonal and sum/difference tests follow from the full PSD constraint.
        if order>=n:skip.update(range(start+nc,start+nc+n*n))
        start+=nc+n*n
    eq=[i for i,z in enumerate(q.hi) if z is not None and i not in skip]
    pos=[i for i,z in enumerate(q.hi) if z is None and i not in skip]
    m=q.matrix;cols=q.width;lo=np.array(q.lo)
    eqscale=np.maximum(1,abs(m[eq]).max(axis=1).toarray().ravel())
    pscale=np.maximum(1,abs(m[pos]).max(axis=1).toarray().ravel())
    parts=[m[eq].multiply(1./eqscale[:,None]),m[pos].multiply(-1./pscale[:,None])]
    rhs=[lo[eq]/eqscale,-lo[pos]/pscale]
    cones=[cb.ZeroConeT(len(eq)),cb.NonnegativeConeT(len(pos))]
    sub=[];rng=[list(range(n))] if order>=n else [
        sorted({0,*range(i,min(n,i+order-1))}) for i in range(1,n,order-2)]
    for g,blocks in enumerate(groups):
        for ids in ([list(range(n))] if g==0 else rng):
            sz=len(ids);keys=[(j,k) for k in ids for j in ids if j<=k];w=len(keys)
            I=[];J=[];V=[]
            for h,(i,j) in enumerate(keys):
                hscale=1. if i==j else 2**.5
                for c,b in blocks:
                    I.append(h);J.append(b*d+q.at[i,j]);V.append(-c*hscale)
            parts.append(sparse.coo_matrix((V,(I,J)),shape=(w,cols)))
            rhs.append(np.zeros(w));cones.append(cb.PSDTriangleConeT(sz));sub.append((ids,blocks))
    mixed=getattr(q,"joint_cones",[])
    for sz,columns in mixed:
        width=sz*(sz+1)//2;assert len(columns)==width
        I=[];J=[];V=[];h=0
        for j in range(sz):
            for i in range(j+1):
                for idx,c in columns[h]:
                    I.append(h);J.append(idx);V.append(-c*(1. if i==j else 2**.5))
                h+=1
        parts.append(sparse.coo_matrix((V,(I,J)),shape=(width,cols)))
        rhs.append(np.zeros(width));cones.append(cb.PSDTriangleConeT(sz))
    sizes0=[len(ids) for ids,_ in sub]+[sz for sz,_ in mixed]
    A=sparse.vstack(parts,format="csc");bvec=np.concatenate(rhs)
    sett=cb.DefaultSettings();sett.verbose=False;sett.max_threads=1
    sett.max_iter=100;sett.time_limit=seconds
    sett.tol_infeas_abs=sett.tol_infeas_rel=sett.tol_feas=2.e-8
    print("cone problem",A.shape,A.nnz,"PSD blocks",len(sub),flush=True)
    if solver=="scs":
        import scs
        nz=len(eq)+len(pos);perm=list(range(nz))
        sizes=[]
        for sz in sizes0:
            sizes.append(sz)
            for i in range(sz):
                for j in range(i,sz):perm.append(nz+j*(j+1)//2+i)
            nz+=sz*(sz+1)//2
        R=scs.solve(dict(A=A[perm].tocsc(),b=bvec[perm],c=np.zeros(cols)),
                    dict(z=len(eq),l=len(pos),s=sizes),verbose=False,max_iters=16000,
                    eps_abs=1.e-6,eps_rel=1.e-6,eps_infeas=2.e-8,time_limit_secs=seconds)
        st=str(R["info"]["status"])
        if "infeasible" not in st:
            if witness_sink is not None and R["x"] is not None and np.isfinite(R["x"]).all():witness_sink.append(R["x"])
            return st,None
        z=np.zeros(nz);z[perm]=R["y"]
    else:
        result=cb.DefaultSolver(sparse.csc_matrix((cols,cols)),np.zeros(cols),A,bvec,cones,sett).solve()
        st=str(result.status)
        if "PrimalInfeasible" not in st:return st,None
        z=np.asarray(result.z)
    nz=len(eq)+len(pos)
    y=np.zeros(len(q.lo));y[eq]=-z[:len(eq)]/eqscale
    y[pos]=np.maximum(0,z[len(eq):nz]/pscale)
    factors=[]
    for sz in sizes0:
        width=sz*(sz+1)//2
        zz=z[nz:nz+width];nz+=width
        a=np.zeros((sz,sz));k,i=np.tril_indices(sz)
        a[i,k]=zz/np.where(i==k,1.,2**.5);a[k,i]=a[i,k]
        ev,vec=np.linalg.eigh(a);factors.append(vec*np.sqrt(np.maximum(0.,ev)))
    assert nz==len(z)
    denom=max(1.e-200,max(abs(y)),*(np.max(abs(L))**2 for L in factors))
    for power in (6,9,12):
        amp=10**power
        weights=[round(float(t/denom)*amp**2) for t in y]
        residual=[0]*cols;right=0
        for j,c in enumerate(weights):
            if not c:continue
            right+=c*q.lo[j]
            for h in range(m.indptr[j],m.indptr[j+1]):residual[m.indices[h]]+=c*int(m.data[h])
        packed=[]
        for (ids,blocks),L in zip(sub,factors):
            Z=np.array([[round(float(u/np.sqrt(denom))*amp) for u in row] for row in L],dtype=object)
            packed.append(Z.tolist())
            Z=Z@Z.T
            for k,i in enumerate(ids):
                for l,j in enumerate(ids[k:],k):
                    val=int(Z[k,l])*(1 if i==j else 2)
                    for c,b in blocks:residual[d*b+q.at[i,j]]+=c*val
        limits=getattr(q,"column_bounds",[2]*len(residual))
        gap=right-sum(cap*abs(r) for cap,r in zip(limits,residual))
        joint=[]
        for (sz,columns),L in zip(mixed,factors[len(sub):],strict=True):
            Z=np.array([[round(float(u/np.sqrt(denom))*amp) for u in row] for row in L],dtype=object)
            joint.append(Z.tolist());Z=Z@Z.T
            k=0
            for j in range(sz):
                for i in range(j+1):
                    val=int(Z[i,j])*(1 if i==j else 2)
                    for ix,c in columns[k]:residual[ix]+=c*val
                    k+=1
        gap=right-sum(cap*abs(r) for cap,r in zip(limits,residual))
        if gap>0:
            cert=dict(gap=gap,weights=[(j,v) for j,v in enumerate(weights) if v],factors=packed)
            if joint:cert["joint"]=joint
            return st,cert
    return st,None


if __name__=="__main__":
    import json
    from pathlib import Path
    ap=argparse.ArgumentParser();ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--tree",type=int,default=45);ap.add_argument("--anchor",type=int,default=9)
    ap.add_argument("--box",type=int);ap.add_argument("--probes",type=int,default=8)
    ap.add_argument("--source",type=int,nargs="+",default=[0]);ap.add_argument("--order",type=int,default=10)
    ap.add_argument("--solver",choices=("clarabel","scs"),default="clarabel")
    ap.add_argument("--seconds",type=int,default=100);args=ap.parse_args()
    n=args.size;p=parents(trees(n)[args.tree]);s=args.anchor;t=time.monotonic()
    extra=[[(-1,0,0),(-3,0,s)]]
    if args.box is not None:
        grid=Enclosure(n,2,60,30,60);extra+=extra_box(grid,p,s,args.box,args.probes)
    q=Physical(p,args.source,[([-1]+[0]*(n-1),s)],extra)
    st,cert=solve(q,args.order,args.seconds,args.solver)
    print("status",st,"exact gap",cert["gap"] if cert else None,"seconds",round(time.monotonic()-t,1),flush=True)
    if cert:
        loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"strong-moment-{n}-{args.tree}-{s}-{args.box}-{args.order}.json"
        loc.write_text(json.dumps(cert))
