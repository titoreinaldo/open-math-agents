"""Condition every central-section and barycenter test on one common blocker direction."""

import argparse
from fractions import Fraction as F
import json
from math import isqrt
import time
import numpy as np
from lens_exact import Enclosure,Q,ceildiv,cosine,mul,sinrange
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays,box_params
from trees import trees,parents,depths
from pathlib import Path


def directed(grid):
    x=grid.xlo;X=grid.xhi;y=grid.ylo;Y=grid.yhi
    def minsqr(a,b):return np.where(a*b<=0,0,np.minimum(a*a,b*b))
    z=np.array([isqrt(max(0,int(u)))+1 for u in Q**2-minsqr(x,X)-minsqr(y,Y)],np.int64)
    _,xx=mul(x[:,None],X[:,None],x,X)
    _,yy=mul(y[:,None],Y[:,None],y,Y)
    # Ignoring the relative sign of the transverse component can only
    # increase the maximum possible dot product of two unit normals.
    upper=np.minimum(Q,xx+yy+ceildiv(z[:,None]*z,Q))
    return {k:grid.power(upper,k) for k in range(1,grid.n)}


def support(R,L,U):
    return ceildiv(np.maximum(R*L[...,None],R*U[...,None]),Q)


class Pivot:
    def __init__(self,grid,steps):
        self.g=grid;self.R=grid.cmax;self.L=-np.roll(self.R,len(grid.clo)//2,axis=1)
        self.P=directed(grid);self.steps=steps

    def intervals(self,p,s,box,upper,anc):
        g=self.g;d=depths(p);a,b,rl,rh=box;xl=cosine(b)[0];xh=cosine(a)[1];yl,yh=sinrange(a,b)
        _,dx=mul(g.xlo,g.xhi,xl,xh);_,dy=mul(g.ylo,g.yhi,yl,yh)
        cs=np.minimum(dx+dy,Q);sx=box_params(box)[0][0]
        allrows={}
        for j in range(1,len(p)):
            if j==s:continue
            u=g.first[d[j]].copy();l=np.zeros(len(u),dtype=np.int64)
            if j in anc[s]:
                cap=g.power(cs,d[s]-d[j]);l=rl*Q//np.maximum(cap,1)
                u=np.where(cap>0,u,-1)
            # Every normalized meridional direction in this cell has
            # dot >= L with the test direction. Intersect r*L <= upper.
            lim=upper[j][None,:];v=self.L
            ll=np.where((v<0)&(lim<0),(-lim)*Q//np.maximum(-v,1),0).max(axis=1)
            uu=np.where(v>0,ceildiv(lim*Q,np.maximum(v,1)),Q).min(axis=1)
            infeas=((v>=0)&(lim<0)).any(axis=1)
            l=np.maximum(l,ll);u=np.minimum(u,uu)
            u=np.where(g.xhi<0,np.minimum(u,ceildiv((-sx)*Q,np.maximum(-g.xhi,1))),u)
            keep=np.flatnonzero((l<=u)&(u>0)&~infeas)
            allrows[j]=(keep,l[keep],u[keep])
        return allrows

    def conditional(self,p,s,box,raw,j,anc,sect,back,batch):
        n=len(p);ds=depths(p);directions=self.intervals(p,s,box,raw,anc)
        if any(len(v[0])==0 for v in directions.values()):return None,0
        ids,L,U=directions[j];states=len(ids);sep=np.arange(self.steps)
        sel=np.repeat(ids,self.steps)
        low=(L[:,None]*(self.steps-sep)+U[:,None]*sep)//self.steps
        high=ceildiv(L[:,None]*(self.steps-sep-1)+U[:,None]*(sep+1),self.steps)
        low=low.ravel();high=high.ravel()
        # A true solid must occur in a remaining pivot cell. Taking each
        # support supremum over their union preserves every true projection.
        answer=np.full_like(raw,-8*Q);alive=0;W=raw.shape[-1]
        for k in range(0,len(sel),batch):
            zz=sel[k:k+batch];lo=low[k:k+batch];hi=high[k:k+batch];B=len(zz)
            a=np.broadcast_to(raw[:,None,:],(n,B,W)).copy()
            a[j]=np.minimum(a[j],support(self.R[zz],lo,hi))
            keep=np.ones(B,dtype=bool)
            for h in range(1,n):
                if h==s or h==j:continue
                if j in anc[h]:
                    c=self.g.desc[ds[h]-ds[j]][zz]
                    a[h]=np.minimum(a[h],ceildiv(hi[:,None]*c,Q))
                if not back or (h not in anc[j] and j not in anc[h]):continue
                hh,l0,u0=directions[h];cap=self.P[abs(ds[j]-ds[h])][np.ix_(zz,hh)]
                if h in anc[j]:
                    ub=np.broadcast_to(u0,cap.shape)
                    lb=np.maximum(l0,lo[:,None]*Q//np.maximum(1,cap))
                else:
                    lb=np.broadcast_to(l0,cap.shape)
                    ub=np.minimum(u0,ceildiv(hi[:,None]*cap,Q))
                can=(lb<=ub)&(cap>0);keep&=can.any(axis=1)
                for b in np.flatnonzero(keep):
                    ix=can[b];hval=support(self.R[hh[ix]],lb[b,ix],ub[b,ix]).max(axis=0)
                    a[h,b]=np.minimum(a[h,b],hval)
            mask=np.flatnonzero(keep)
            if len(mask):mask=mask[margins(a[:,mask])<=0]
            if sect and len(mask):mask=mask[section_margins(a[:,mask])<=0]
            if len(mask):
                alive+=len(mask);answer=np.maximum(answer,a[:,mask].max(axis=1))
        if not alive:return None,states*self.steps
        return answer,states*self.steps-alive

    def box(self,p,s,box,raw,opt):
        anc=[]
        for j in range(len(p)):
            a=set();u=p[j]
            while u>=0:a.add(u);u=p[u]
            anc.append(a)
        order=sorted(set(range(1,len(p)))-{s},key=lambda j:(j not in anc[s],-sum(j in v for v in anc),j))
        narrowed=raw.copy();killed=0
        for rnd in range(opt.rounds):
            changed=False
            for j in order:
                nxt,drop=self.conditional(p,s,box,narrowed,j,anc,not opt.no_section,opt.back,opt.batch)
                killed+=drop
                if nxt is None:return (rnd,j,killed),None
                changed|=np.any(nxt<narrowed);narrowed=nxt
            if not changed:break
        return None,narrowed


def main(opt):
    tm=time.monotonic();n=opt.size;s=opt.anchor;p=parents(trees(n)[opt.tree])
    base=Path(__file__).resolve().parents[1]/".desk"/"global"
    g=Enclosure(n);f=Pivot(Enclosure(n,opt.angle,60,opt.z,60),opt.radius)
    boxes,V=arrays(g,p,s);keep=np.flatnonzero(margins(V)<=0)
    if len(keep):keep=keep[section_margins(V[:,keep])<=0]
    tot=len(keep);keep=keep[opt.start:opt.end];out={};surv=[]
    loc=base/f"pivot-{n}-{opt.tree}-{s}-{opt.angle}-{opt.z}-{opt.radius}-{opt.rounds}-{opt.back}-{opt.start}.json"
    for i,b in enumerate(keep):
        cert,vals=f.box(p,s,boxes[b],V[:,b],opt)
        if cert:out[int(b)]=cert
        else:surv.append(int(b))
        if (i+1)%10==0 or i+1==len(keep):
            loc.write_text(json.dumps(dict(total=tot,excluded=out,survive=surv)))
            print("tree",opt.tree,"mark",s,"processed",i+1,"of",len(keep),"new exact exclusions",len(out),
                  "remaining tested",len(surv),"seconds",round(time.monotonic()-tm,1),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=109)
    ap.add_argument("--anchor",type=int,default=8);ap.add_argument("--angle",type=int,default=10)
    ap.add_argument("--z",type=int,default=8);ap.add_argument("--radius",type=int,default=2)
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int)
    ap.add_argument("--rounds",type=int,default=2);ap.add_argument("--back",action="store_true")
    ap.add_argument("--batch",type=int,default=48);ap.add_argument("--no-section",action="store_true")
    main(ap.parse_args())
