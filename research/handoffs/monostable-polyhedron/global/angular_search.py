"""Use the angle of a blocking edge and require a connected tree at every step."""

import argparse
from fractions import Fraction
import json
import time
from free_normals import ROOT,InvalidShape,QhullError,arborescence,certify,data,linprog,np,start_shapes


def state(b,metric):
    g,dg,vol,faces=data(b)
    return center_state(b,metric,g,dg,faces)


def center_state(b,metric,g,dg,faces):
    h=1-b@g
    a=b/h[:,None]
    v=a*metric
    radius=np.linalg.norm(v,axis=1)
    di=v[None,:,:]-v[:,None,:]
    gap=np.linalg.norm(di,axis=2)
    if radius.min()<1.e-7:raise InvalidShape("vanishing support vector")
    unit=v/radius[:,None];dh=di/np.maximum(gap[:,:,None],1.e-12)
    score=np.einsum("ic,ijc->ij",unit,dh)
    score[gap<1.e-9]=-2.
    return score,(g,dg,h,a,unit,radius,dh,gap),faces


def jacobian(cache,metric,i,j):
    g,dg,h,a,unit,radius,dh,gap=cache
    d=dh[i,j];u=unit[i]
    z=np.einsum("ij,ij->i",d,u)[:,None]
    rj=(u-z*d)/np.maximum(gap[i,j,None],1.e-12)
    ri=((d-z*u)/radius[i,None]-rj)*metric
    rj=rj*metric
    qi=np.einsum("rc,rc->r",ri,a[i])
    qj=np.einsum("rc,rc->r",rj,a[j])
    grad=np.einsum("rc,fck->rfk",qi[:,None]*a[i]+qj[:,None]*a[j],dg)
    ids=np.arange(len(i))
    grad[ids,i]+=(ri+qi[:,None]*g)/h[i,None]
    grad[ids,j]+=(rj+qj[:,None]*g)/h[j,None]
    return grad.reshape(len(i),-1)


def connected(score,root=None):
    n=len(score)
    best=-3.;ans=None
    for r in range(n) if root is None else [root]:
        i=np.delete(np.arange(n),r);j=arborescence(score,r)[i];value=score[i,j].min()
        if value>best:ans=(r,i,j);best=value
    return best,ans


def optimize(b,metric,iterations,rng,root=None,calc=state,target=3.e-7,grad=jacobian):
    score,cache,fac=calc(b,metric);current,(r,i,j)=connected(score,root)
    start=current;rad=.045
    for it in range(iterations):
        if current>target:break
        scale=np.repeat(np.maximum(.25,np.linalg.norm(b,axis=1)),3)
        J=grad(cache,metric,i,j)*scale
        vals=score[i,j]
        lp=linprog(np.r_[np.zeros(b.size),-1.],A_ub=np.c_[-J,np.ones(len(i))],b_ub=vals,
                   bounds=[(-rad,rad)]*b.size+[(None,None)],method="highs")
        if not lp.success:break
        length=lp.x[-1]-current
        if length<1.e-10:break
        # A least-squares minimum-norm update removes gratuitous distortions
        # of unconstrained faces when many box corners solve the same LP.
        keep=vals+J@lp.x[:-1]<lp.x[-1]+1.e-7
        ls=np.linalg.lstsq(J[keep],lp.x[-1]-vals[keep],rcond=1.e-8)[0] if keep.any() else lp.x[:-1]
        choices=[u for u in (ls,lp.x[:-1]) if np.max(abs(u))<=rad*1.2]
        accepted=None
        for u in choices:
            step=(u*scale).reshape(b.shape)
            for f in (1.,.5,.25,.125,.0625):
                nb=b+f*step
                try:ns,nc,nf=calc(nb,metric);nv,(nr,ni,nj)=connected(ns,r)
                except (InvalidShape,QhullError):continue
                if nv>current+max(1.e-11,.06*f*length):
                    if accepted is None or nv>accepted[0]:accepted=(nv,nb,ns,nc,nr,ni,nj,f)
                    break
        if accepted is None:
            rad*=.4
            if rad<1.e-6:break
        else:
            current,b,score,cache,r,i,j,f=accepted
            rad=min(.14,rad*(1.25 if f>=.5 else .65))
    return current,b,start,r,it


def seeds(n,base):
    out=[]
    for f in sorted(base.glob(f"survey-best-{n}-*.json")):
        from tree_survey import Family
        v=json.loads(f.read_text());out.append((Family(v["parent"],v["cap"]).support(np.array(v["x"])),96,f.stem))
    for f in sorted(base.glob("spiral-*.json")):
        from spirals import Family
        v=json.loads(f.read_text());l=v.get("lengths")
        if l is None or sum(l)+1!=n:continue
        out.append((Family(l).support(np.array(v["x"])),96,f.stem))
    for f in sorted(base.glob("spatial-*.json")):
        from spatial import Spatial
        v=json.loads(f.read_text());l=v["lengths"]
        if sum(l)+1!=n:continue
        x=np.array(v["x"]);a=Spatial(l,v["eps"],v["parent"]).geometry(x)[0]
        sc=min(512,max(1,round(1./np.sqrt(x[-1]))))
        a[:,0]*=sc*np.sqrt(x[-1]);out.append((a,sc,f.stem))
    for lab,x in [("Reshetov",start_shapes())]+[(f.stem,np.array([[float(Fraction(t)) for t in r]
            for r in json.loads(f.read_text())["planes"]])) for f in sorted(base.glob("witness-14*.json"))]:
        if len(x)==n+1:
            sc=max(1,round(np.ptp(x[:,1:])/max(1.e-9,np.ptp(x[:,0]))))
            for i in range(len(x)):
                a=np.delete(x,i,axis=0)*np.array([sc,1,1]);a/=np.max(abs(a[:,1:]))
                out.append((a,sc,f"{lab}-drop-{i}"))
    return out


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--size",type=int,default=13)
    ap.add_argument("--seed",type=int,default=41231);ap.add_argument("--runs",type=int,default=100)
    ap.add_argument("--iterations",type=int,default=70);args=ap.parse_args()
    rng=np.random.default_rng(args.seed);folder=ROOT/".desk"/"global"
    starters=seeds(args.size,folder);rng.shuffle(starters);best=-3.;t=time.monotonic()
    # Numerical derivatives are used only during discovery.
    b=start_shapes()*[16.,1.,1.];metric=np.array([1/16.,1.,1.])
    sc,cache,_=state(b,metric);_,(r,i,j)=connected(sc)
    q=rng.normal(size=b.shape);eps=1.e-6
    fd=(state(b+eps*q,metric)[0][i,j]-state(b-eps*q,metric)[0][i,j])/(2*eps)
    assert np.allclose(jacobian(cache,metric,i,j)@q.ravel(),fd,atol=6.e-6,rtol=2.e-5)
    for k in range(args.runs):
        b,sc,lab=starters[k%len(starters)];sc=int(sc)
        if k>=len(starters):b=b+rng.normal(0,.01+(k%4)*.009,b.shape)*np.maximum(.3,np.linalg.norm(b,axis=1))[:,None]
        try:z,out,begin,r,it=optimize(b,np.array([1./sc,1.,1.]),args.iterations,rng)
        except (InvalidShape,QhullError):continue
        if z>best or k%12==0:print("trial",k,lab,"bottleneck",z,"start",begin,"iterations",it,
                                     "seconds",round(time.monotonic()-t,1),flush=True)
        if z>best:
            best=z
            (folder/f"angle-connected-{args.size}-{args.seed}.json").write_text(json.dumps(
                dict(margin=z,b=out.tolist(),scale=sc,source=lab,root=int(r))))
        if z>1.e-9:
            f=certify(out,sc,dict(seed=args.seed,start=k,source=lab))
            if f:print("EXACT",f,flush=True);break
