"""Optimize an affine class with the metric eliminated by a small semidefinite program."""

import argparse
from functools import lru_cache
import json
import time
from conic import np,cb,sparse,triangle
from scipy.optimize import minimize
from angular_search import connected,seeds
from free_normals import ROOT,InvalidShape,QhullError,certify,data
from santalo import centered


def fit_metric(a,i,j,floor):
    v=a[j]-a[i];la=np.linalg.norm(a[i],axis=1);lv=np.linalg.norm(v,axis=1)
    if min(la.min(),lv.min())<2.e-6:raise InvalidShape("coincident or vanished polar points")
    u=a[i]/la[:,None];e=v/lv[:,None]
    q=(u[:,:,None]*e[:,None,:]+e[:,:,None]*u[:,None,:])/2
    vec=np.asarray([triangle(x) for x in q]);one=triangle(np.eye(3))
    A=sparse.csc_matrix(np.row_stack((np.r_[one,0.],np.c_[-vec,np.ones(len(i))],np.c_[-np.eye(6),np.zeros(6)])))
    rhs=np.r_[1.,np.zeros(len(i)),-floor*one]
    opt=cb.DefaultSettings();opt.verbose=False;opt.max_threads=1
    opt.tol_gap_abs=opt.tol_gap_rel=opt.tol_feas=3.e-10
    sol=cb.DefaultSolver(sparse.csc_matrix((7,7)),np.r_[np.zeros(6),-1.],A,rhs,
                         [cb.ZeroConeT(1),cb.NonnegativeConeT(len(i)),cb.PSDTriangleConeT(3)],opt).solve()
    if str(sol.status) not in ("Solved","AlmostSolved"):raise InvalidShape("metric optimization failed")
    Q=np.zeros((3,3));row,col=np.tril_indices(3)
    Q[row,col]=np.asarray(sol.x[:6])/np.where(row==col,1.,2**.5);Q[col,row]=Q[row,col]
    scores=np.einsum("ic,ic->i",u@Q,e);mu=np.asarray(sol.z[1:1+len(i)])
    w=(e@Q-scores[:,None]*u)*mu[:,None]/la[:,None]
    y=(u@Q-scores[:,None]*e)*mu[:,None]/lv[:,None]
    return min(scores),Q,w,y


def score(a,M):
    d=a[None,:,:]-a[:,None,:]
    norm=np.linalg.norm(a,axis=1)[:,None]*np.linalg.norm(d,axis=2)
    z=np.einsum("ic,ijc->ij",a@M,d)/np.maximum(norm,1.e-12)
    z[norm<1.e-10]=-2.
    return z


def whitening(b,metric):
    b=b-b.mean(axis=0);u,s,v=np.linalg.svd(b,full_matrices=False)
    if s[-1]<1.e-7:raise InvalidShape("flat affine class")
    c=v.T*np.sqrt(len(b))/s
    inv=v.T*s/np.sqrt(len(b));M=inv.T@metric@inv
    return b@c,M/np.trace(M)


def optimize(b,M,rng,o,run):
    allbest=(-100.,None,None);r0=None
    for phase in range(o.phases):
        b,M=whitening(b,M);a,ds=centered(b)
        if phase and phase%3==2:
            V,_=np.linalg.qr(rng.normal(size=(3,3)));e=10**rng.uniform(-3.,0.,3)
            M=.70*M+.30*((V*(e/sum(e)))@V.T)
        start,(r,i,j)=connected(score(a,M),r0 if phase%3==1 else None)
        @lru_cache(maxsize=3)
        def ev(xx):
            arr=np.array(xx).reshape(b.shape)
            try:aa,ds=centered(arr);s,Q,w,y=fit_metric(aa,i,j,o.floor)
            except (InvalidShape,QhullError,np.linalg.LinAlgError):return 2.,np.zeros(arr.size),None
            grad=-np.einsum("c,fck->fk",w.sum(axis=0),ds)
            np.add.at(grad,i,w-y);np.add.at(grad,j,y)
            return -s,-grad.ravel(),Q
        x=b.ravel();ini=ev(tuple(x))
        if ini[2] is None:break
        if run==0 and phase==0:
            d=rng.normal(size=len(x));de=3.e-5
            fd=(ev(tuple(x+de*d))[0]-ev(tuple(x-de*d))[0])/(2*de)
            print("metric envelope directional derivative",float(ini[1]@d),"difference quotient",fd,flush=True)
        rad=o.radius*(1. if phase%3 else .65)
        bounds=list(zip(x-rad,x+rad))
        sol=minimize(lambda x:ev(tuple(x))[:2],x,jac=True,bounds=bounds,method="L-BFGS-B",
                     options=dict(maxiter=o.iterations,gtol=5.e-9,ftol=1.e-14,maxls=38))
        z=ev(tuple(sol.x))
        if z[2] is None:break
        M=z[2];b=sol.x.reshape(b.shape);a,_=centered(b)
        s,(r0,i,j)=connected(score(a,M))
        if s>allbest[0]:allbest=(s,a.copy(),M.copy())
        if s>1.e-9:break
    return allbest


def starts(n,base):
    opts=[]
    for p in sorted(base.glob(f"centered-tree-{n}-*.json")):
        rec=json.loads(p.read_text());opts.append((p.stem,np.asarray(rec["b"]),np.diag([.0001,1.,1.])))
    for glob in ("santalo","angle-connected","continuation","map-best"):
        for p in sorted(base.glob(f"{glob}-{n}-*.json")):
            rec=json.loads(p.read_text());b=np.asarray(rec["b"])
            M=np.asarray(rec["metric"]) if "metric" in rec else np.diag([1./rec["scale"]**2,1.,1.])
            if glob!="santalo":
                g=data(b)[0];b=b/(1-b@g)[:,None]
            opts.append((p.stem,b,M))
    for b,sc,desc in seeds(n,base):
        try:g=data(b)[0];a=b/(1-b@g)[:,None]
        except (InvalidShape,QhullError):continue
        opts.append((desc,a,np.diag([1./sc**2,1.,1.])))
    return opts


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=13);ap.add_argument("--seed",type=int,default=99176)
    ap.add_argument("--runs",type=int,default=40);ap.add_argument("--phases",type=int,default=4)
    ap.add_argument("--iterations",type=int,default=65);ap.add_argument("--radius",type=float,default=.38)
    ap.add_argument("--floor",type=float,default=.003);o=ap.parse_args()
    base=ROOT/".desk"/"global";rng=np.random.default_rng(o.seed);tm=time.monotonic();best=-100.
    cases=starts(o.size,base);rng.shuffle(cases)
    for run in range(o.runs):
        name,b,M=cases[run%len(cases)]
        if run>=len(cases):b=b+rng.normal(0,.035,b.shape)
        try:s,a,m=optimize(b,M.copy(),rng,o,run)
        except (InvalidShape,QhullError,np.linalg.LinAlgError):continue
        if s>best or run%8==0:print("case",run,name,"profiled margin",s,"seconds",round(time.monotonic()-tm,1),flush=True)
        if s>best:
            best=s;(base/f"metric-shape-{o.size}-{o.seed}.json").write_text(json.dumps(
                dict(margin=s,b=a.tolist(),metric=m.tolist(),source=name)))
        if s>1.e-9:
            loc=certify(a@np.linalg.cholesky(m),1,dict(seed=o.seed,start=run,source=name))
            if loc:print("exact verified witness",loc,flush=True);break
