"""Certify a common system of centroid masses in all meridional directions."""

import argparse
import json
from pathlib import Path
import time
from math import gcd
from conic import np,sparse
from scipy.optimize._highspy import _core as hs
from lens_exact import Enclosure,Q,ceildiv
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays
from trees import depths,parents,trees


def build(bounds,s,sources,extra=False,precision=2000,levels=()):
    n,W=bounds.shape;half=W//2
    up=ceildiv(bounds*precision,Q)
    if sources=="all":src=list(range(n))
    elif sources=="anchors":src=[0,s]
    else:src=[0]
    cols=(1+len(src))*n
    e=np.eye(cols,dtype=np.int64)
    H=e[:n]
    block={k:e[(i+1)*n:(i+2)*n] for i,k in enumerate(src)}
    rows=[];rhs=[];eq=[]
    def put(r,b=0,same=False):
        rows.append(r);rhs.append(b);eq.append(same)
    put(H.sum(axis=0),1,True)
    for r in H:put(-4*r,-1)
    for k,S in block.items():
        put(S.sum(axis=0),1,True);put(S[k],0,True)
        for j,r in enumerate(S):
            if j!=k:
                put(-27*r,-10);put(4*H[j]-r)
    for w in range(W):
        w2=(w+half)%W
        h=up[:,w]@H
        put(h)
        for k,S in block.items():
            t=up[:,w]@S
            put(3*t,-int(up[k,w]))
            put(3*(4*h-t),-int(up[k,w2]))
    if extra:
        # coordinate range at the known contact a0 with facet 0,
        # and the contact a0/x_s with the opposite support face s.
        w=W//2   # angle zero, root direction
        lo=-up[:,0];hi=up[:,w]
        for k,S in block.items():
            put(3*precision*S[0]-(precision-hi[k])*H[0])
            put((9*precision-lo[k])*H[0]-3*precision*S[0])
            a,b=int(lo[s]),min(-1,int(hi[s]));l,r=int(lo[k]),int(hi[k])
            if a<=b<0:
                from fractions import Fraction as F
                vals=[F(t,z) for z in (a,b) for t in (l,r)]
                c=min(vals);d=max(vals)
                put(3*d.denominator*S[s]-(d.denominator-d.numerator)*H[s])
                put((9*c.denominator-c.numerator)*H[s]-3*c.denominator*S[s])
    if levels:
        from shadow_cuts import shadow_rows
        shadow_rows(up,H,block,put,precision,levels)
    return sparse.csr_matrix(np.stack(rows)),np.array(rhs),np.array(eq)


def certify(A,b,eq):
    cols=A.shape[1];m=len(b)
    h=hs._Highs();h.setOptionValue("output_flag",False);h.setOptionValue("threads",1)
    scale=np.maximum(1,abs(A).max(axis=1).toarray().ravel())
    mat=sparse.csr_matrix(A.multiply(1./scale[:,None]))
    lo=b/scale;hi=np.where(eq,lo,hs.kHighsInf)
    h.addCols(cols,[0.]*cols,[0.]*cols,[1.]*cols,0,[0]*(cols+1),[],[])
    h.addRows(m,lo,hi,mat.nnz,mat.indptr.astype(np.int32),mat.indices.astype(np.int32),mat.data)
    h.run()
    if h.getModelStatus()!=hs.HighsModelStatus.kInfeasible:return None
    _,has,ray=h.getDualRay()
    if not has:return None
    raw=ray/scale
    raw[~eq]=np.maximum(raw[~eq],0.)
    for p in (6,9,12,15):
        w=[round(float(t)*10**p/max(abs(raw))) for t in raw]
        used=[(i,x) for i,x in enumerate(w) if x]
        lhs=[0]*cols;right=0
        for i,x in used:
            right+=int(b[i])*x
            for h in range(A.indptr[i],A.indptr[i+1]):
                lhs[A.indices[h]]+=x*int(A.data[h])
        gap=right-sum(max(0,z) for z in lhs)
        if gap>0:return {"gap":gap,"weights":used}
    return None


def check_tree(grid,p,source_type,allboxes=False,stride=3,levels=()):
    n=len(p);ds=depths(p);proof={};openbox=[]
    for s in sorted(range(1,n),key=lambda j:-ds[j]):
        if ds[s]<4:break
        boxes,v=arrays(grid,p,s)
        if not boxes:continue
        ix=np.flatnonzero(margins(v)<=0)
        if len(ix):ix=ix[section_margins(v[:,ix,:])<=0]
        # Probe the hardest angular cell first when a single survivor suffices.
        if not allboxes and len(ix):ix=ix[np.argsort(margins(v[:,ix,:]))]
        local={}
        for b in ix:
            local_rows=build(v[:,b,::stride],s,source_type,True,levels=levels)
            cert=certify(*local_rows)
            if cert is None:
                openbox.append((s,int(b)))
                if not allboxes:return proof,openbox
            else:local[int(b)]=cert
        proof[s]=local
    return proof,openbox


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--tree",type=int)
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int)
    ap.add_argument("--sources",choices=("root","anchors","all"),default="anchors")
    ap.add_argument("--all-boxes",action="store_true");ap.add_argument("--stride",type=int,default=3)
    ap.add_argument("--shadow",type=int,nargs="*",default=[])
    args=ap.parse_args();n=args.size;start=time.monotonic()
    root=Path(__file__).resolve().parents[1]/".desk"/"global"
    g=Enclosure(n,2,60,30,60);table=trees(n)
    ix=json.loads((root/"combined-ten.json").read_text())["remaining"] if args.tree is None else [args.tree]
    assert 60%args.stride==0
    closed={};opened=[]
    for i in ix:
        if i<args.start or args.end is not None and i>=args.end:continue
        proof,survive=check_tree(g,parents(table[i]),args.sources,args.all_boxes,args.stride,args.shadow)
        if survive:opened.append((i,survive[0],len(survive)))
        else:closed[i]=proof
        if args.tree is not None or (len(opened)+len(closed))%20==0:
            print("tree",i,"LP certified boxes",sum(map(len,proof.values())),"survivors",len(survive),
                  "cumulative trees",len(closed),"elapsed",round(time.monotonic()-start,1),flush=True)
    suffix="-shadow" if args.shadow else ""
    name=f"angular-transport-{n}-{args.tree}-{args.sources}-{args.stride}-{args.start}{suffix}.json"
    (root/name).write_text(json.dumps(dict(certificates=closed,open=opened)))
    print("covered",len(closed),"open",len(opened),"elapsed",round(time.monotonic()-start,1),flush=True)
