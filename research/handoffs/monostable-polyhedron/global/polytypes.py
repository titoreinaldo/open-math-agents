"""Explore simple polyhedron types using convex liftings of spring embeddings."""

import argparse
import gzip
import json
import time
from itertools import combinations
from conic import np,cb,sparse,triangle
from free_normals import ROOT,InvalidShape,QhullError,certify,data,arborescence
from scipy.spatial import ConvexHull


def decode(buf,n):
    a=[];p=0
    for i in range(n):
        k=buf[p];p+=1;a.append(tuple(buf[p:p+k]));p+=k
    assert p==len(buf) and all(i in a[j] for i,r in enumerate(a) for j in r)
    f=[(i,j,k) for i,r in enumerate(a) for j,k in zip(r,r[1:]+r[:1]) if i<min(j,k)]
    assert len(f)==2*n-4
    return a,f


def maps(n):
    dat=gzip.decompress((ROOT/".desk"/"global"/f"triangulations-{n}.bin.gz").read_bytes());w=7*n-12
    assert len(dat)%w==0
    return [dat[i:i+w] for i in range(0,len(dat),w)]


def realization(adj,faces,outer,weights):
    n=len(adj);border=faces[outer];inside=[i for i in range(n) if i not in border]
    L=-weights.copy();np.fill_diagonal(L,weights.sum(axis=1))
    y=np.zeros((n,2));y[list(border)]=[[0.,0.],[0.,1.],[1.,0.]]
    y[inside]=np.linalg.solve(L[np.ix_(inside,inside)],-L[np.ix_(inside,border)]@y[list(border)])
    left={(i,j):h for h,(a,b,c) in enumerate(faces) for i,j in [(a,b),(b,c),(c,a)]}
    aff={};start=int(outer==0);aff[start]=np.zeros(3);todo=[start]
    while todo:
        f=todo.pop();a,b,c=faces[f]
        for i,j in ((a,b),(b,c),(c,a)):
            other=left[j,i]
            if other==outer:continue
            edge=y[j]-y[i];delta=weights[i,j]*edge[[1,0]]*[-1.,1.]
            plane=aff[f]+np.r_[delta,-delta@y[i]]
            if other in aff:
                if max(abs(plane-aff[other]))>1.e-7*(1+max(abs(plane))):raise InvalidShape("inconsistent lifting")
            else:aff[other]=plane;todo.append(other)
    z=np.zeros(n)
    for f,coef in aff.items():
        ids=list(faces[f]);z[ids]=y[ids]@coef[:2]+coef[2]
    yc=np.c_[y,np.ones(n)];z-=yc@np.linalg.solve(yc[list(border)],z[list(border)])
    if min(z[inside])<=1.e-12:raise InvalidShape("flat embedding")
    v=np.c_[y,z]
    hull=ConvexHull(v)
    if {tuple(sorted(t)) for t in hull.simplices}!={tuple(sorted(t)) for t in faces}:raise InvalidShape("hull mismatch")
    v-=v.mean(axis=0);ev,rot=np.linalg.eigh(v.T@v/n)
    return (v@rot)/np.sqrt(ev)


def metrics(a,adj,rng,tries=3):
    n=len(a);I=np.eye(3)
    diff=a[None,:,:]-a[:,None,:]
    R=(np.einsum("ic,ijd->ijcd",a,diff)+np.einsum("id,ijc->ijcd",a,diff))/2
    R/=np.maximum(1.e-12,np.linalg.norm(a,axis=1)[:,None]*np.linalg.norm(diff,axis=2))[:,:,None,None]
    mask=np.array([[j in adj[i] for j in range(n)] for i in range(n)])
    def tree(M,r):
        sc=np.einsum("ijcd,cd->ij",R,M);sc[~mask]=-10.
        i=np.delete(np.arange(n),r);j=arborescence(sc,r)[i]
        return min(sc[i,j]),j
    def fit(r,pp):
        i=np.delete(np.arange(n),r)
        q=np.array([triangle(R[j,k]) for j,k in zip(i,pp)])
        A=sparse.csc_matrix(np.row_stack((np.r_[triangle(I),0.],np.c_[-q,np.ones(len(q))],
                                         np.c_[-np.eye(6),np.zeros(6)])))
        # A small isotropic component suppresses artificial rank-one ties.
        b=np.r_[1.,np.zeros(len(q)),-.00001*triangle(I)]
        opt=cb.DefaultSettings();opt.verbose=False;opt.max_threads=1
        out=cb.DefaultSolver(sparse.csc_matrix((7,7)),np.r_[np.zeros(6),-1.],A,b,
                             [cb.ZeroConeT(1),cb.NonnegativeConeT(len(q)),cb.PSDTriangleConeT(3)],opt).solve()
        if out.x is None:return None
        Z=np.zeros((3,3));j,i=np.tril_indices(3);Z[i,j]=np.array(out.x[:6])/np.where(i==j,1.,2**.5);Z[j,i]=Z[i,j]
        return Z
    seen={};best=-100.;bestM=None;br=None
    for trial in range(tries):
        if trial==0:M=I/3
        else:
            U,_=np.linalg.qr(rng.normal(size=(3,3)));vals=10**rng.uniform(-3.,0.,3);M=(U*(vals/sum(vals)))@U.T
        picks=sorted([(tree(M,r)[0],r) for r in range(n)],reverse=True)
        for _,r in picks[:min(4,n)]:
            m=M
            for h in range(6):
                val,j=tree(m,r)
                if val>best:best=val;bestM=m;br=r
                key=(r,tuple(j))
                if key in seen:break
                seen[key]=True;m=fit(r,j)
                if m is None:break
    return best,bestM,br


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--size",type=int,default=13)
    ap.add_argument("--runs",type=int,default=300);ap.add_argument("--seed",type=int,default=3141)
    ap.add_argument("--tries",type=int,default=3);args=ap.parse_args()
    rng=np.random.default_rng(args.seed);tab=maps(args.size);n=args.size;seq=rng.permutation(len(tab))
    t=time.monotonic();best=-100.;valid=0;base=ROOT/".desk"/"global"
    for k in range(args.runs):
        index=int(seq[k%len(seq)]);adj,fc=decode(tab[index],n);outer=rng.integers(len(fc))
        W=np.zeros((n,n))
        for i,r in enumerate(adj):
            for j in r:
                if j>i:W[i,j]=W[j,i]=np.exp(rng.uniform(-1.5,1.5))
        try:
            b=realization(adj,fc,outer,W)
            if k%3:
                scale=.33 if k%3==1 else .8
                v=rng.dirichlet(np.full(n,.4))@b;b-=scale*v
            g=data(b)[0];a=b/(1-b@g)[:,None];z,M,r=metrics(a,adj,rng,args.tries)
        except (InvalidShape,QhullError,np.linalg.LinAlgError):continue
        valid+=1
        if z>best or k%50==0:print("trial",k,"map",index,"margin",z,"best",best,
                                    "valid",valid,"seconds",round(time.monotonic()-t,1),flush=True)
        if z>best:
            best=z;(base/f"map-best-{n}-{args.seed}.json").write_text(json.dumps(
                dict(map=index,b=b.tolist(),metric=M.tolist(),margin=z,root=int(r),outer=int(outer))))
        if z>1.e-7:
            cp=np.linalg.cholesky(M);loc=certify(b@cp,1,dict(seed=args.seed,start=k,map=index))
            if loc:print("EXACT",loc,flush=True);break
