"""Split simultaneous meridional normal boxes and contract the three-component blocker inequalities."""
import argparse
import json
from math import isqrt
from pathlib import Path
import time
import numpy as np
from lens_exact import Enclosure,Q,ceildiv
from lens_marginals import margins
from section_boxes import section_margins
from slice_gram import arrays,box_params
from trees import trees,parents


def maxquad(l,h,a,b):
    # Four times the upper bound of x*(y-x) on the box [l,h]x[a,b].
    return max(yy*yy if 2*l<=yy<=2*h else max(4*l*(yy-l),4*h*(yy-h)) for yy in (a,b))


def root_up(k):
    q=isqrt(k)
    return q+(q*q!=k)


class Partition:
    def __init__(self,g,p,s,v,box):
        self.n=len(p);self.parent=p;self.s=s;self.V=v.copy();self.w=v.shape[1];m=self.w//4
        self.C=np.array([g.clo,g.slo],dtype=np.int64);self.err=g.chi-g.clo+g.shi-g.slo
        self.H=v+self.err
        self.axes=[(self.C[i]>0,self.C[i]<0) for i in range(2)]
        self.prim=np.array([[-v[:,0],v[:,2*m]],[-v[:,m],v[:,3*m]],
                    [np.zeros(self.n,dtype=np.int64),np.full(self.n,Q,dtype=np.int64)]]).transpose(2,0,1).copy()
        self.prim[0]=[[Q,Q],[0,0],[0,0]];self.prim[s,2]=[0,0]
        self.prim[:,0,0]=np.maximum(self.prim[:,0,0],self.prim[s,0,0])
        self.prim[s,0]=box_params(box)[0];self.prim[s,1]=box_params(box)[1]
        # A simultaneous reflection across the meridional plane can fold
        # every transverse coordinate positive for the edge inequalities.
        # This only enlarges the admissible projection and retains all E tests.
        children=[[] for _ in p]
        for i,j in enumerate(p[1:],1):children[j].append(i)
        codes=[None]*self.n;self.ordered=[]
        for j in reversed(range(self.n)):
            ids=children[j];codes[j]=(j==s,tuple(sorted(codes[i] for i in ids)))
            for i,k in zip(ids,ids[1:]):
                if codes[i]==codes[k]:self.ordered.append((i,k))

    def contract(self,z):
        n=self.n;C=self.C;H=self.H
        for rnd in range(4):
            old=z.copy()
            for i in (0,1):
                j=1-i
                v=Q*H-np.minimum(z[:,j,0,None]*C[j],z[:,j,1,None]*C[j])
                pos,neg=self.axes[i]
                z[:,i,1]=np.minimum(z[:,i,1],ceildiv(v[:,pos],C[i,pos]).min(axis=1))
                z[:,i,0]=np.maximum(z[:,i,0],(v[:,neg]//C[i,neg]).max(axis=1))
            for j,k in self.ordered:
                z[j,1,1]=min(z[j,1,1],z[k,1,1]);z[k,1,0]=max(z[j,1,0],z[k,1,0])
            if (z[:,:,0]>z[:,:,1]).any():return False
            for j in range(1,n):
                t=self.parent[j]
                Hs=sum(max(0,int(z[j,i,0]),-int(z[j,i,1]))**2 for i in (0,1))
                if Hs>Q*Q:return False
                z[j,2,1]=min(z[j,2,1],root_up(Q*Q-Hs))
                u=[[int(v) for v in m] for m in z[j]]
                parent=[[int(v) for v in m] for m in z[t]]
                E=[maxquad(*u[l],*parent[l]) for l in range(3)]
                if sum(E)<0:return False
                for dim in range(3):
                    e=sum(E)-E[dim];opts=[]
                    for y in parent[dim]:
                        rad=y*y+e
                        if rad>=0:
                            r=root_up(rad);opts.append(((y-r)//2,ceildiv(y+r,2)))
                    if not opts:return False
                    z[j,dim,0]=max(z[j,dim,0],min(v[0] for v in opts))
                    z[j,dim,1]=min(z[j,dim,1],max(v[1] for v in opts))
                    if e<0:
                        r=isqrt(-e)
                        if u[dim][0]>=0:z[t,dim,0]=max(z[t,dim,0],r)
                        if u[dim][1]<=0:z[t,dim,1]=min(z[t,dim,1],-r)
            if (z[:,:,0]>z[:,:,1]).any():return False
            if np.array_equal(old,z):break
        return True

    def state(self,z):
        if not self.contract(z):return 1,None
        v=np.minimum(self.V,sum(ceildiv(np.maximum(z[:,i,0,None]*self.C[i],z[:,i,1,None]*self.C[i]),Q)
                                for i in range(2))+self.err)
        # Compute the leading ordered support inequalities in all directions.
        u=np.argsort(v,axis=0);top=np.take_along_axis(v,u[-4:],axis=0);ids=u[-4:]
        gap=(-top.sum(axis=0)).max()
        for i in range(self.n):
            h=np.array([*top[1:]])[::-1].copy()
            # Sorted top three after omitting i.
            for k in range(3):
                h[k]=np.where((ids[3-k:]==i).any(axis=0),top[2-k],top[3-k])
            gap=max(gap,(-9*v[i]-10*(h[0]+h[1])-7*h[2]).max())
        if gap>0:return 2,None
        if section_margins(v[:,None,:])[0]>0:return 3,None
        return 0,v

    def search(self,depth,budget):
        stack=[(self.prim.copy(),0,1)];leaves=[];pending=[];used=0;stats=[0]*4
        while stack and used<budget:
            z,lev,at=stack.pop();used+=1;code,V=self.state(z)
            if code:leaves.append((at,code));stats[code]+=1;continue
            if lev>=depth:pending.append(at);continue
            # Give precedence to labels that can determine many radii in
            # the polar section, then split their longest planar coordinate.
            high=V.max(axis=0);lower=-np.roll(V,self.w//2,axis=1).max(axis=0)
            low=(-np.roll(V,self.w//2,axis=1)).max(axis=0)
            balance=np.minimum(1.,np.maximum(0,(V-low)/(Q*.22)))
            need=(balance*(1.+(high-V<.06*Q))).mean(axis=1)
            width=(z[:,:2,1]-z[:,:2,0])*(.45+need[:,None])
            width[0]=width[self.s]=0
            j,k=np.unravel_index(width.argmax(),width.shape);l,h=map(int,z[j,k])
            if h-l<=1:pending.append(at);continue
            mid=(h+l)//2;a=z.copy();b=z.copy();a[j,k,1]=mid;b[j,k,0]=mid
            stack.append((b,lev+1,2*at+1));stack.append((a,lev+1,2*at))
        pending.extend(at for z,lev,at in stack)
        return used,stats,leaves,pending


def run(o):
    g=Enclosure(o.size);p=parents(trees(o.size)[o.tree]);s=o.anchor;tm=time.monotonic()
    boxes,V=arrays(g,p,s);ix=np.flatnonzero(margins(V)<=0)
    if len(ix):ix=ix[section_margins(V[:,ix])<=0]
    out={};closed=0
    for k in ix[o.start:o.end]:
        f=Partition(g,p,s,V[:,k],boxes[k]);used,stat,leaves,pending=f.search(o.depth,o.budget)
        out[int(k)]=dict(nodes=used,counts=stat,proof=leaves if not pending else [],remaining=len(pending))
        closed+=not pending
        print("cell",k,"nodes",used,"exclusions",stat[1:],"pending",len(pending),"closed cells",closed,
              "seconds",round(time.monotonic()-tm,1),flush=True)
    base=Path(__file__).resolve().parents[1]/".desk"/"global"
    (base/f"partition-{o.size}-{o.tree}-{s}-{o.start}-{o.end}-{o.depth}.json").write_text(json.dumps(out))


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--size",type=int,default=10)
    a.add_argument("--tree",type=int,default=109);a.add_argument("--anchor",type=int,default=8)
    a.add_argument("--depth",type=int,default=9);a.add_argument("--budget",type=int,default=20000)
    a.add_argument("--start",type=int,default=0);a.add_argument("--end",type=int,default=4);run(a.parse_args())
