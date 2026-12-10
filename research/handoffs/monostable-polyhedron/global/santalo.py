"""Fit blocker trees while translating the polar to its exact geometric center condition."""

import argparse
from fractions import Fraction
import json
import time
from angular_search import connected,optimize,seeds
from free_normals import ROOT,InvalidShape,QhullError,ConvexHull,certify,data,np,start_shapes


def centered(b):
    p=b.mean(axis=0);hull=ConvexHull(b-p)
    if -hull.equations[:,3].max()<1.e-7:raise InvalidShape("flat polar")
    v=hull.equations[:,:3]/-hull.equations[:,3,None]
    fan=ConvexHull(v).simplices
    own=(v[fan].sum(axis=1)@(b-p).T).argmax(axis=1)
    dist=np.ones(len(v));s=p.copy()
    for it in range(24):
        vs=v/dist[:,None];tri=vs[fan];add=tri.sum(axis=1)
        weight=abs(np.linalg.det(tri));vol=weight.sum()
        weight/=vol;mean=weight@add/4
        moment=np.einsum("ti,tj->tij",add,add)+np.einsum("tvi,tvj->tij",tri,tri)
        tens=weight[:,None,None]*moment;M=tens.sum(axis=0)
        delta=np.linalg.solve(M/4-4*np.outer(mean,mean),mean)
        # Newton decrement is invariant under invertible linear coordinate changes.
        if mean@delta<2.e-25:break
        shift=v@delta
        frac=min(1.,.8/max(1.e-20,float((-shift/dist).max())))
        while frac>1.e-8:
            dt=dist+frac*shift
            test=abs(np.linalg.det((v/dt[:,None])[fan])).sum()
            if test<vol or mean@delta<1.e-13:break
            frac*=.5
        if frac<=1.e-8:raise InvalidShape("center iteration stopped")
        s-=frac*delta;dist=dt
    else:raise InvalidShape("center iteration did not converge")
    part=np.zeros((len(b),3,3));np.add.at(part,own,tens)
    ds=np.linalg.solve(M[None,:,:],part)
    return b-s,ds


def state(b,metric):
    a,ds=centered(b);v=a*metric;radius=np.linalg.norm(v,axis=1)
    di=v[None,:,:]-v[:,None,:];gap=np.linalg.norm(di,axis=2)
    if radius.min()<1.e-7:raise InvalidShape("zero normal")
    dh=di/np.maximum(gap[:,:,None],1.e-12);u=v/radius[:,None]
    sc=np.einsum("ic,ijc->ij",u,dh);sc[gap<1.e-9]=-2
    return sc,(a,ds,u,radius,dh,gap),None


def gradient(cache,metric,i,j):
    a,ds,unit,radius,dh,gap=cache
    d=dh[i,j];u=unit[i];score=np.einsum("ij,ij->i",d,u)[:,None]
    rj=(u-score*d)/np.maximum(gap[i,j,None],1.e-12)
    ri=((d-score*u)/radius[i,None]-rj)*metric;rj=rj*metric
    zz=-np.einsum("ri,fij->rfj",ri+rj,ds)
    diag=np.arange(len(i));zz[diag,i]+=ri;zz[diag,j]+=rj
    return zz.reshape(len(i),-1)


def run(o):
    base=ROOT/".desk"/"global";rng=np.random.default_rng(o.seed)
    opts=seeds(o.size,base);rng.shuffle(opts)
    for path in sorted(base.glob(f"continuation-{o.size}-*.json"))+sorted(base.glob(f"angle-connected-{o.size}-*.json")):
        rec=json.loads(path.read_text());opts.insert(0,(np.array(rec["b"]),rec["scale"],path.stem))
    b=start_shapes()*[16.,1.,1.];metric=np.array([1/16,1.,1.])
    a,ds=centered(b);assert np.linalg.norm(data(a)[0])<1.e-9
    sc,c,_=state(b,metric);z,(r,i,j)=connected(sc)
    dt=rng.normal(size=b.shape);eps=2.e-7
    fd=(state(b+eps*dt,metric)[0][i,j]-state(b-eps*dt,metric)[0][i,j])/(2*eps)
    assert np.allclose(fd,gradient(c,metric,i,j)@dt.ravel(),atol=2.e-6,rtol=6.e-5)
    print("Santaló centroid and analytic derivative checked",flush=True)
    best=-3.;started=time.monotonic()
    for run in range(o.runs):
        b,sc,desc=opts[run%len(opts)];sc=int(sc)
        # Keep the initial centered physical shape as one starting convention.
        if run%2==0:
            try:g,_,_,_=data(b);b=b/(1-b@g)[:,None]
            except (InvalidShape,QhullError):continue
        if run>=len(opts):b=b+rng.normal(0,.01+(run%4)*.009,b.shape)*np.maximum(.3,np.linalg.norm(b,axis=1))[:,None]
        m=np.array([1./sc,1.,1.])
        try:z,out,begin,r,it=optimize(b,m,o.iterations,rng,calc=state,grad=gradient)
        except (InvalidShape,QhullError,np.linalg.LinAlgError):continue
        if z>best or run%16==0:print("trial",run,desc,"margin",z,"start",begin,
                                    "seconds",round(time.monotonic()-started,1),flush=True)
        if z>best:
            best=z;c=centered(out)[0]
            (base/f"santalo-{o.size}-{o.seed}.json").write_text(json.dumps(dict(b=c.tolist(),scale=sc,margin=z,root=int(r),source=desc)))
        if z>1.e-9:
            f=certify(centered(out)[0],sc,dict(seed=o.seed,start=run,source=desc))
            if f:print("EXACT",f,flush=True);return


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=13);ap.add_argument("--runs",type=int,default=100)
    ap.add_argument("--seed",type=int,default=37621);ap.add_argument("--iterations",type=int,default=55)
    run(ap.parse_args())
