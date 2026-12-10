"""Free support-plane search with the exact shape derivative of the volume centroid."""

from itertools import combinations
import json
from pathlib import Path
import sys

from conic import np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull, QhullError

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from geometry import NORMALS, Solid
from fractions import Fraction


class InvalidShape(ValueError):
    pass


def data(b):
    h = ConvexHull(b)
    if -h.equations[:,-1].max() < 1.e-5:
        raise InvalidShape("origin not safely inside the polar")
    v = h.equations[:,:3]/(-h.equations[:,3,None])
    ph = ConvexHull(v)
    tri = v[ph.simplices]
    s = tri.sum(axis=1)
    owner = (s@b.T).argmax(axis=1)
    w = np.abs(np.linalg.det(tri))
    w /= w.sum()
    g = w@s/4
    first = np.zeros_like(b)
    np.add.at(first,owner,w[:,None]*s)
    ss = (np.einsum("ti,tj->tij",s,s)+np.einsum("tvi,tvj->tij",tri,tri))
    dg = np.zeros((len(b),3,3))
    np.add.at(dg,owner,-w[:,None,None]*ss/4)
    dg += g[None,:,None]*first[:,None,:]
    return g,dg,ph.volume, np.bincount(owner,minlength=len(b))


def gram(b,metric):
    g,dg,vol,faces = data(b)
    d = 1-b@g
    a = b/d[:,None]
    am = a*metric
    prod = am@a.T
    diag = np.diag(prod)
    if min(diag)<1.e-9:
        raise InvalidShape("near-zero polar vector")
    r = prod/diag[:,None]
    np.fill_diagonal(r,-np.inf)
    return r,(g,dg,d,a,am,diag),vol,faces


def gradients(b,cache,i,j):
    g,dg,d,a,am,diag = cache
    r = (am[i]*a[j]).sum(axis=1)/diag[i]
    vi = (am[j]-2*r[:,None]*am[i])/diag[i,None]
    vj = am[i]/diag[i,None]
    w = r[:,None]*(a[j]-a[i])
    jac = np.einsum('ki,fij->kfj',w,dg)
    k = np.arange(len(i))
    jac[k,i,:] += (vi-r[:,None]*g)/d[i,None]
    jac[k,j,:] += (vj+r[:,None]*g)/d[j,None]
    return r-1,jac.reshape(len(i),-1)


def arborescence(r,root):
    n=len(r)
    done=np.zeros(n,dtype=bool);done[root]=True
    p=np.arange(n)
    while not done.all():
        v=np.where((~done[:,None])&done[None,:],r,-np.inf)
        i,j=np.unravel_index(v.argmax(),v.shape)
        done[i]=True;p[i]=j
    return p


def certify(b,xscale,record):
    for prec in (10**5,10**8,10**12):
        planes=[(tuple(Fraction(round(float(v)*prec),prec*(xscale if i==0 else 1))
                       for i,v in enumerate(row)),1) for row in b]
        # An inequality can become redundant as the polyhedral type changes.
        try:
            active=ConvexHull(np.asarray([x for x,h in planes],dtype=float)).vertices
            body=Solid([planes[k] for k in active])
        except (ValueError,QhullError):
            continue
        st=body.statuses()
        if st.count("stable")==1 and "boundary" not in st:
            record=dict(record,scale=xscale,faces=len(active),stable=st.index("stable"),
                        planes=[[str(q) for q in planes[k][0]] for k in active])
            loc=ROOT/".desk"/"global"/f"witness-{len(active)}-{record['seed']}-{record['start']}.json"
            loc.write_text(json.dumps(record))
            return loc
    return None


def solve(b,xscale,root,its=150,fixed=False):
    metric=np.array([1./xscale**2,1.,1.])
    rad=.08
    rr,cache,vol,faces=gram(b,metric)
    i=np.delete(np.arange(len(b)),root)
    p=arborescence(rr,root) if fixed else rr.argmax(axis=1)
    j=p[i]
    succ=0
    for it in range(its):
        vals,jac=gradients(b,cache,i,j)
        val=min(vals)
        if val>2.e-7:break
        scale=np.repeat(np.maximum(.4,np.linalg.norm(b,axis=1)),3)
        # Trust-region linearization of the minimum signed blocker margin.
        lp=linprog(np.r_[np.zeros(b.size),-1.],A_ub=np.c_[-jac*scale, np.ones(len(i))],b_ub=vals,
                   bounds=[(-rad,rad)]*b.size+[(None,None)],method="highs")
        if not lp.success:break
        step=(lp.x[:-1]*scale).reshape(b.shape)
        target=lp.x[-1]
        if target-val<1.e-10:break
        accepted=False
        for frac in (1.,.5,.25,.125,.0625):
            bb=b+frac*step
            try:
                nr,nc,nv,nf=gram(bb,metric)
            except (InvalidShape,QhullError):
                continue
            nj=j if fixed else nr.argmax(axis=1)[i]
            nextval=min(nr[i,nj])-1
            if nextval>val+max(2.e-12,.12*frac*(target-val)):
                b,rr,cache,vol,faces,j=bb,nr,nc,nv,nf,nj
                rad=min(.18,rad*(1.3 if frac==1 else .8))
                succ+=1
                accepted=True
                break
        if not accepted:
            rad*=.4
            if rad<1.e-7:break
    true=np.sort(rr.max(axis=1)-1)[1]
    return true,b,it,succ


def start_shapes():
    normals=np.array(NORMALS,dtype=float)
    return (normals.T*256/(normals**2).sum(axis=1)).T


def check():
    b=start_shapes()*np.array([16.,1.,1.])
    m=np.array([1/256,1,1])
    rr,c,vol,f=gram(b,m)
    assert np.where(rr.max(axis=1)<1)[0].tolist()==[10]
    g0,dg= c[:2]
    rng=np.random.default_rng(413)
    for k in range(4):
        direction=rng.normal(size=b.shape)
        delta=1.e-6
        rp,cp,_,_=gram(b+delta*direction,m)
        rm,cm,_,_=gram(b-delta*direction,m)
        ee=np.einsum('fij,fj->i',dg,direction)
        assert np.allclose((cp[0]-cm[0])/(2*delta),ee,atol=2.e-7,rtol=2.e-6)
        i=np.arange(len(b));j=rr.argmax(axis=1)
        vals,jac=gradients(b,c,i,j)
        measured=(rp[i,j]-rm[i,j])/(2*delta)
        assert np.allclose(measured,jac@direction.ravel(),atol=2.e-6,rtol=4.e-6)
    return True


if __name__=="__main__":
    import argparse,time
    parser=argparse.ArgumentParser()
    parser.add_argument("--seed",type=int,default=10)
    parser.add_argument("--runs",type=int,default=60)
    parser.add_argument("--faces",type=int,default=13)
    parser.add_argument("--iterations",type=int,default=100)
    parser.add_argument("--from-witness")
    args=parser.parse_args()
    print("centroid and blocker derivatives checked",check(),flush=True)
    seed=args.seed
    rng=np.random.default_rng(seed)
    n=args.faces
    src=start_shapes() if not args.from_witness else np.array([
        [float(Fraction(t)) for t in row] for row in json.loads(Path(args.from_witness).read_text())["planes"]])
    atlas=sorted(combinations(range(len(src)),len(src)-n))
    rng.shuffle(atlas)
    best=-100.
    tm=time.monotonic()
    for trial in range(args.runs):
        omit=atlas[trial%len(atlas)]
        xscale=16 if (trial//len(atlas))%3!=2 else 32
        b=np.delete(src,omit,axis=0)*np.array([xscale,1,1])
        if trial//len(atlas)%4 in (1,3):b+=rng.normal(0,.015,size=b.shape)
        try:
            rr,_,_,_=gram(b,np.array([1./xscale**2,1.,1.]))
            score=rr.max(axis=1)-1
            root=np.argsort(score)[(trial//len(atlas)//2)%2]
            margin,b,it,accepted=solve(b,xscale,root,args.iterations,fixed=(trial//len(atlas))%3!=1)
        except (InvalidShape,QhullError):continue
        if margin>best or trial%20==0:
            best=max(margin,best)
            print(trial,omit,"margin",margin,"best",best,"steps",accepted,it,
                  "elapsed",round(time.monotonic()-tm,1),flush=True)
        if margin>2.e-7:
            loc=certify(b,xscale,dict(seed=seed,start=trial,omit=omit))
            if loc:
                print("EXACT",loc,flush=True)
                break
        if margin>=best-1.e-10:
            (ROOT/".desk"/"global"/f"free-best-{n}-{seed}.json").write_text(json.dumps(
                 dict(margin=margin,b=b.tolist(),xscale=xscale,omit=omit,root=int(root))))

