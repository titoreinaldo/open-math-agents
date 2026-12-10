"""Certify a signed joined-section integral from inner and outer meridional sectors."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
import time
import numpy as np
from lens_exact import Enclosure,Q
from slice_gram import arrays
from lens_marginals import margins
from section_boxes import section_margins
from shadow_norm import root
from trees import trees,parents


def fun(x,c,m):
    a=x+c;h=4*c/m
    if a<=0:return (0,0,0)
    v=(a/(a+h))**m;s=h/(a+h)
    return a*a*v,a*v*(2+m*s),v*(1+m*s+m*(m+1)*s*s/2)


@lru_cache(maxsize=None)
def threshold(c,m):
    target=F(m+2,m+4)**(m+2)
    a=-c;b=c
    while fun(b,c,m)[2]<target:b*=2
    for _ in range(25):
        x=(a+b)/2
        if fun(x,c,m)[2]<=target:a=x
        else:b=x
    return a,fun(a,c,m)[2]


def rational_sector(widths,dirs,k,w,c,m,pos):
    a,b=widths;U,V=dirs[k],dirs[(k+1)%len(dirs)]
    area=F(U[0]*V[1]-U[1]*V[0],a*b)
    xs=sorted((F(0),F(w[0]*U[0]+w[1]*U[1],a),F(w[0]*V[0]+w[1]*V[1],b)))
    t,beta=threshold(c,m);ht,dt,_=fun(t,c,m);ht-=beta*t*t;dt-=2*beta*t
    def at(x):
        H,D,V=fun(x,c,m);H-=beta*x*x;D-=2*beta*x;V-=beta
        if x<=t:return (0,0,0) if pos else (H,D,V)
        if not pos:return ht+dt*(x-t),dt,0
        return H-ht-dt*(x-t),D-dt,V
    vel=[at(x) for x in xs];a,b,d=xs
    if a==d:return area*vel[0][2]
    lo=vel[0][1] if a==b else (vel[1][0]-vel[0][0])/(b-a)
    hi=vel[1][1] if b==d else (vel[2][0]-vel[1][0])/(d-b)
    return area*(hi-lo)/(d-a)


def setup(g,values):
    # Opposite directions are constructed by exact negation. Approximation
    # error from replacing each unit vector costs <= its 1-norm error.
    W=len(g.clo);half=W//2
    C=[int(x) for x in g.clo[:half]];S=[int(x) for x in g.slo[:half]]
    C=np.asarray(C+[-x for x in C],dtype=np.int64);S=np.asarray(S+[-x for x in S],dtype=np.int64)
    err=np.maximum(abs(C-g.clo),abs(C-g.chi))+np.maximum(abs(S-g.slo),abs(S-g.shi))
    val=values+err[None,None,:]
    inner=val.max(axis=0)
    # The virtual normals are also valid since -K/3 is contained in K.
    lower=np.concatenate((-np.roll(val,half,axis=2),(-val)//3),axis=0)
    low0=np.maximum(lower,0);low1=np.maximum(np.roll(lower,-1,axis=2),0)
    assert max(int(inner.max()),int(low0.max()))<10*Q
    i=(low0*low1).argmax(axis=0)[None,:,:]
    l=np.take_along_axis(low0,i,axis=0)[0];r=np.take_along_axis(low1,i,axis=0)[0]
    flags=np.min(np.minimum(np.minimum(l,r),inner),axis=1)>0
    return inner,l,r,list(zip(C.tolist(),S.tolist())),flags


def approximate(inner,l,r,dirs,w,c,m):
    c=float(c);t,beta=map(float,threshold(F(c),m));A=4*c/m
    def base(x):
        z=np.maximum(0.,x+c);u=A/(z+A);v=(z/(z+A))**m
        return z*z*v-beta*x*x,z*v*(2+m*u)-2*beta*x,v*(1+m*u+m*(m+1)*u*u/2)-beta
    ht,dt,_=base(t)
    def at(x,pos):
        h,d,q=base(x);line=ht+dt*(x-t)
        if pos:return (np.where(x>t,h-line,0.),np.where(x>t,d-dt,0.),np.where(x>t,q,0.))
        return np.where(x>t,line,h),np.where(x>t,dt,d),np.where(x>t,0.,q)
    C=np.asarray(dirs,dtype=float);cross=C[:,0]*np.roll(C[:,1],-1)-C[:,1]*np.roll(C[:,0],-1)
    proj=C@np.array(w,dtype=float)
    def values(p0,p1,pos):
        x=proj/p0;y=np.roll(proj,-1)/p1
        h,d,q=at(0.,pos)
        def gd(z):
            hz,dz,qz=at(z,pos);small=abs(z)<1.e-6;u=np.where(small,1.,z)
            g=np.where(small,d+q*z,(hz-h)/u)
            gp=np.where(small,q,(dz-g)/u)
            return g,gp
        g,gp=gd(x);v,vp=gd(y);same=abs(y-x)<1.e-7
        dd=np.where(same,(gp+vp)/2,(v-g)/np.where(same,1.,y-x))
        return np.sum(cross/(p0*p1)*dd,axis=1)
    return values(np.maximum(inner,1),np.maximum(np.roll(inner,-1,axis=1),1),False)+values(np.maximum(l,1),np.maximum(r,1),True)


def replay(data,b,w,c,m):
    inner,l,r,dirs,valid=data;assert valid[b]
    return sum(rational_sector((int(inner[b,k]),int(inner[b,(k+1)%len(dirs)])),dirs,k,w,c,m,False)+
               rational_sector((int(l[b,k]),int(r[b,k])),dirs,k,w,c,m,True) for k in range(len(dirs)))


def scan(o):
    n=o.size;g=Enclosure(n,o.step,o.rad,30,o.dirs);p=parents(trees(n)[o.tree]);tm=time.monotonic()
    boxes,v=arrays(g,p,o.anchor)
    idx=np.flatnonzero(margins(v)<=0)
    if len(idx):idx=idx[section_margins(v[:,idx,:])<=0]
    if not len(idx):return print("no boxes after earlier necessary conditions")
    data=setup(g,v[:,idx,:]);inner,l,r,dirs,valid=data
    choices=[(F(1),F(k,4)) for k in range(-4,5)]+[(F(0),F(1)),(F(0),F(-1))]
    results={};maxreject=0;least=float("inf")
    for w in choices:
        for c in (F(1),F(3,2),F(2)):
            for m in o.extra:
                num=approximate(inner,l,r,dirs,w,c,m)
                if valid.any():least=min(least,float(num[valid].min()))
                for b in np.flatnonzero(valid&(num<0)):
                    k=int(idx[b])
                    if k in results:continue
                    gap=replay(data,int(b),w,c,m)
                    if gap<0:
                        bits=max(0,gap.denominator.bit_length()-(-gap.numerator).bit_length()+1)
                        assert -gap>=F(1,2**bits)
                        results[k]=dict(w=list(map(str,w)),c=str(c),m=m,negative_margin_power=bits)
    print("tree",o.tree,"mark",o.anchor,"boxes",len(idx),"bounded sectors",int(sum(valid)),
          "additional exact exclusions",len(results),"least signed upper estimate",least,
          "seconds",round(time.monotonic()-tm,1),flush=True)
    loc=root/".desk"/"global"/f"join-boxes-{n}-{o.tree}-{o.anchor}-{o.step}-{o.rad}-{o.dirs}.json"
    loc.write_text(json.dumps(results))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=718)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--dirs",type=int,default=60)
    ap.add_argument("--rad",type=int,default=60);ap.add_argument("--step",type=int,default=2)
    ap.add_argument("--extra",type=int,nargs="+",default=[8,24]);scan(ap.parse_args())
