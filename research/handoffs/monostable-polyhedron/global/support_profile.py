"""Homogeneous tree support functions with Lagrange bounds on a marked normal."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import time
from conic import np
from scipy.optimize import minimize
from grouped import GroupBounds
from lens_exact import Enclosure,Q,cosine,ceildiv
from joint_path_support import folded,ranked
from trees import trees,parents


class Profile:
    def __init__(self,n,angles,exact):
        A=self.A=angles;self.exact=exact
        ang=np.arange(A+1)
        if exact:
            co=np.array([cosine(F(i,A)) for i in range(A+1)],dtype=np.int64)
            self.lo=co[1:,0];self.hi=co[:-1,1]
            self.cap=np.maximum(0,co[np.maximum(0,abs(ang[:-1,None]-ang[None,:-1])-1),1])
        else:
            c=np.cos(np.pi*ang/A);self.lo=c[1:];self.hi=c[:-1]
            self.cap=np.maximum(0,c[np.maximum(0,abs(ang[:-1,None]-ang[None,:-1])-1)])
        self.n=n

    def support(self,p,source,w,scale,shift,norm):
        ex=self.exact;A=self.A;raw=-10**15 if ex else -1.e50
        if source<0:keys=[(j,0) for j in range(5)];coeff=(1,0);want=(4,0)
        else:keys=[(j,k) for j in range(3) for k in range(2)];coeff=(10,7);want=(2,1)
        ix={r:i for i,r in enumerate(keys)};children=[[] for _ in p]
        for j,h in enumerate(p[1:],1):children[h].append(j)
        joins={v:[(ix[j,k],ix[v[0]-j,v[1]-k]) for j,k in keys if j<=v[0] and k<=v[1]] for v in keys}
        value={};angle=folded(w);ib=[i for i in range(A) if i<=angle*A<=i+1]
        for j in range(len(p)-1,-1,-1):
            b=np.full((len(keys),A),raw);f=shift[j]+(9*scale if j==source else 0)
            def score(v):
                if j==0:
                    if ex:cl,ch=cosine(angle)
                    else:cl=ch=np.cos(np.pi*float(angle))
                    return max(cl*v,ch*v)+(Q if ex else 1)*norm[j]
                return (self.hi if v>=0 else self.lo)*v+(Q if ex else 1)*norm[j]
            b[0]=score(f)
            if j!=source:
                for v,c in zip(((1,0),(0,1)),coeff):
                    if v in ix:b[ix[v]]=score(f+c*scale)
            for child in children[j]:
                a=value.pop(child);b=np.stack([np.maximum.reduce([b[u]+a[t] for u,t in joins[k]]) for k in keys])
            if j:
                # A nonnegative subtree payoff is maximized at the largest
                # permitted child radius. A zero radius bounds a negative payoff.
                present=b.max(axis=1)>raw//2
                z=np.maximum(b,0)
                c=(self.cap[None,:,:]*z[:,None,:]).max(axis=2)
                if ex:c=ceildiv(c,Q)
                value[j]=np.where(present[:,None],c,raw)
            else:return b[ix[want],ib].max()


def dual(P,p,src,w,lo,hi,rlo,rhi,shift,norm,scale=1):
    val=P.support(p,src,w,scale,shift,norm)
    return val-np.where(shift>=0,lo,hi)@shift-np.where(norm>=0,rlo,rhi)@norm


def optimize(coarse,fine,g,p,s,ids,V,src,w,steps,allnodes):
    n=len(p);W=V.shape[1];half=W//2;ang=F(w-half,half)
    lo=-V[:,(w+half)%W];hi=V[:,w]
    rl=np.zeros(n,dtype=np.int64);rh=np.full(n,Q,dtype=np.int64)
    rl[0]=rh[0]=Q;rl[s]=min(g.box[j][2] for j in ids);rh[s]=max(g.box[j][3] for j in ids)
    # Let the bounded source use its known projection as well when useful.
    active=sorted(({s,src}-{0,-1}) if not allnodes else set(range(1,n)))
    def unpack(x,integer=False):
        sh=np.zeros(n,dtype=np.int64 if integer else float);no=sh.copy()
        sh[active]=x[:-1];no[s]=x[-1];return sh,no
    def fun(x):
        sh,no=unpack(x)
        return dual(coarse,p,src,ang,lo/Q,hi/Q,rl/Q,rh/Q,sh,no)
    z=np.zeros(len(active)+1);val=fun(z)
    opt=minimize(fun,z,method="Powell",bounds=[(-38.,38.)]*len(z),
                 options=dict(maxiter=steps,xtol=.08,ftol=3.e-4))
    if opt.fun<val:z=opt.x
    # Keep multiplier coefficients small enough for int64 support products.
    scale=64;sh,no=unpack(np.rint(z*scale).astype(int),True)
    bound=int(dual(fine,p,src,ang,lo,hi,rl,rh,sh,no,scale))
    return bound,sh.tolist(),no.tolist()


def run(o):
    n=o.size;p=parents(trees(n)[o.tree]);s=o.anchor;grid=Enclosure(n);gg=GroupBounds(grid,p,s);cells=gg.open
    if o.cell is not None:cells=[o.cell]
    for b in o.part:cells=gg.halves(cells)[int(b)]
    coarse=Profile(n,o.coarse,False);fine=Profile(n,o.fine,True)
    queue=[(cells,0,"")];cert=[];opened=[];tm=time.monotonic()
    while queue:
        ids,level,key=queue.pop();V=gg.V[:,ids].max(axis=1);best=10**30;record=None
        raw=ranked(V)[:o.probes]
        if o.root_only:raw=[(0,0,0)]
        for _,src,w in raw:
            val,sh,no=optimize(coarse,fine,gg,p,s,ids,V,src,w,o.steps,o.allnodes)
            if val/(4 if src<0 else 36)<best:
                best=val/(4 if src<0 else 36);record=(src,w,val,sh,no)
            if val<0:break
        print("tree",o.tree,"mark",s,"group",key,"cells",len(ids),"normalized upper",round(best/(64*Q),7),
              "best source,direction",record[:2],"seconds",round(time.monotonic()-tm,1),flush=True)
        if record[2]<0:cert.append(dict(cells=ids,source=record[0],w=record[1],upper=record[2],sh=record[3],norm=record[4]))
        elif level<o.level and len(ids)>1:
            for i,sub in enumerate(gg.halves(ids)):queue.append((sub,level+1,key+str(i)))
        else:opened+=ids
    f=Path(__file__).resolve().parents[1]/".desk"/"global"/f"profile-{n}-{o.tree}-{s}-{o.fine}-{o.part}-{o.level}-{o.probes}-{o.cell}.json"
    f.write_text(json.dumps(dict(cert=cert,open=opened)))
    print("certified cells",sum(len(v["cells"]) for v in cert),"open",len(opened),flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--size",type=int,default=10)
    a.add_argument("--tree",type=int,default=431);a.add_argument("--anchor",type=int,default=4)
    a.add_argument("--cell",type=int);a.add_argument("--part",default="");a.add_argument("--level",type=int,default=1)
    a.add_argument("--coarse",type=int,default=50);a.add_argument("--fine",type=int,default=400)
    a.add_argument("--probes",type=int,default=3);a.add_argument("--steps",type=int,default=3)
    a.add_argument("--root-only",action="store_true");a.add_argument("--allnodes",action="store_true");run(a.parse_args())
