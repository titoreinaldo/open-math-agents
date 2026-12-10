"""Outward integer enclosures for spherical blocker paths and capped barycenters."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
import time

import numpy as np
from trees import depths,parents,trees

Q=10**6
HIGH=10**30
PI0=3141592653589793238462643383279
PI1=PI0+1


def ceildiv(n,d):
    return -((-n)//d)


def arctan(x):
    s=F(0)
    for k in range(80):
        a=(-1)**k*x**(2*k+1)/(2*k+1)
        s+=a
    return s,s+x**161/161


def check_pi():
    a,b=arctan(F(1,5));c,d=arctan(F(1,239))
    assert F(PI0,HIGH)<16*a-4*d<=16*b-4*c<F(PI1,HIGH)


@lru_cache(maxsize=None)
def cosine(angle):
    """Bounds scaled by Q for cos(pi*angle)."""
    angle=F(angle)%2
    if angle>1:angle=2-angle
    if angle==0:return Q,Q
    if angle==F(1,2):return 0,0
    if angle==1:return -Q,-Q
    if angle>F(1,2):
        l,h=cosine(1-angle)
        return -h,-l
    a,b=angle.numerator,angle.denominator
    xlo=PI0*a//b;xhi=ceildiv(PI1*a,b)
    lo=hi=tl=th=HIGH
    for k in range(1,19):
        den=HIGH**2*(2*k-1)*(2*k)
        tl=tl*xlo*xlo//den
        th=ceildiv(th*xhi*xhi,den)
        if k%2:lo-=th;hi-=tl
        else:lo+=tl;hi+=th
    # After the positive eighteenth term, error lies in [-next term,0].
    lo-=ceildiv(th*xhi*xhi,HIGH**2*37*38)
    return (lo*Q//HIGH,ceildiv(hi*Q,HIGH))


def sincos(a):
    return cosine(F(1,2)-a),cosine(a)


def sinrange(a,b):
    v=[sincos(t)[0] for t in (a,b)]
    return min(x[0] for x in v), Q if a<=F(1,2)<=b else max(x[1] for x in v)


def mul(a,b,c,d):
    vals=np.broadcast_arrays(a*c,a*d,b*c,b*d)
    return np.minimum.reduce(vals)//Q,ceildiv(np.maximum.reduce(vals),Q)


class Enclosure:
    def __init__(self,n,step=2,rad=60,zsteps=30,dirs=60,lut=720,planar=False):
        assert 180%step==0 and 90%step==0 and n>=4 and rad>=3 and zsteps>0 and dirs>0
        check_pi()
        self.n=n;self.rad=rad;self.step=step;self.lut=lut
        degrees=[F(k,lut) for k in range(lut+1)]
        self.keys=np.array([-cosine(a)[0] for a in degrees],dtype=np.int64)
        self.powers={}
        for d in range(2,n+1):
            self.powers[d]=np.array([ceildiv(cosine(a/d)[1]**d,Q**(d-1)) for a in degrees],dtype=np.int64)
        g=[F(k,180) for k in range(0,180,step)];d=F(step,180)
        coeff=[(cosine(a+d)[0],cosine(a)[1],*sinrange(a,a+d)) for a in g]
        gl,gh,sl,sh=np.array(coeff,dtype=np.int64).T
        zlo=np.array([-Q+2*Q*k//zsteps for k in range(zsteps)])
        zhi=np.array([-Q+ceildiv(2*Q*(k+1),zsteps) for k in range(zsteps)])
        if planar:
            zlo=zhi=np.array([-Q,Q],dtype=np.int64)
        yl,yh=mul(sl[:,None],sh[:,None],zlo,zhi)
        self.xlo,self.ylo=np.broadcast_arrays(gl[:,None],yl)
        self.xhi,self.yhi=np.broadcast_arrays(gh[:,None],yh)
        self.xlo=self.xlo.ravel();self.xhi=self.xhi.ravel()
        self.ylo=self.ylo.ravel();self.yhi=self.yhi.ravel()
        ws=[sincos(F(k,dirs)) for k in range(-dirs,dirs)]
        self.slo,self.shi=np.array([s for s,c in ws],dtype=np.int64).T
        self.clo,self.chi=np.array([c for s,c in ws],dtype=np.int64).T
        _,wx=mul(self.xlo[:,None],self.xhi[:,None],self.clo,self.chi)
        _,wy=mul(self.ylo[:,None],self.yhi[:,None],self.slo,self.shi)
        self.cmax=np.clip(wx+wy,-Q,Q)
        self.desc=[self.cmax]+[self.power(self.cmax,k+1) for k in range(1,n)]
        self.first={k:self.power(self.xhi,k) for k in range(1,n)}

    def power(self,upper,steps):
        if steps==1:return np.maximum(0,upper)
        # keys[m] <= -upper certifies an angular distance of at least m*pi/lut.
        m=np.searchsorted(self.keys,-np.clip(upper,-Q,Q),side="right")-1
        return self.powers[steps][np.maximum(0,m)]

    @lru_cache(maxsize=None)
    def table(self,dist):
        boxes=[]
        for sl in range(90,180,self.step):
            sa=F(sl,180);sb=F(sl+self.step,180)
            for ri in range(self.rad//3,self.rad):
                rlo=ri*Q//self.rad;rhi=ceildiv((ri+1)*Q,self.rad)
                if -3*rhi*cosine(sb)[0]<Q**2 or rlo>self.power(cosine(sa)[1],dist):continue
                boxes.append((sa,sb,rlo,rhi))
        B=len(boxes);W=len(self.chi)
        out={(h,k):np.zeros((B,W),dtype=np.int64)
             for h in range(dist+1) for k in range(self.n-dist)}
        for b,(sa,sb,rlo,rhi) in enumerate(boxes):
            coslo,coshi=cosine(sb)[0],cosine(sa)[1]
            sinlo,sinhi=sinrange(sa,sb)
            _,cx=mul(self.xlo,self.xhi,coslo,coshi)
            _,cy=mul(self.ylo,self.yhi,sinlo,sinhi)
            cm=np.clip(cx+cy,-Q,Q)
            _,wx=mul(coslo,coshi,self.clo,self.chi)
            _,wy=mul(sinlo,sinhi,self.slo,self.shi)
            ca=np.clip(wx+wy,-Q,Q)
            for h in range(dist+1):
                if h==0:
                    out[h,0][b]=self.chi
                    for k in range(1,self.n-dist):out[h,k][b]=self.power(self.chi,k+1)
                elif h==dist:
                    out[h,0][b]=ceildiv(np.maximum(rlo*ca,rhi*ca),Q)
                    for k in range(1,self.n-dist):out[h,k][b]=ceildiv(rhi*self.power(ca,k+1),Q)
                else:
                    upper=self.first[h]
                    divisor=self.power(cm,dist-h)
                    lower=rlo*Q//np.maximum(1,divisor)
                    keep=(divisor>0)&(lower<=upper)
                    if not keep.any():
                        for k in range(self.n-dist):out[h,k][b]=-8*Q
                        continue
                    v=self.cmax[keep]
                    out[h,0][b]=ceildiv(np.maximum(upper[keep,None]*v,lower[keep,None]*v).max(axis=0),Q)
                    for k in range(1,self.n-dist):
                        out[h,k][b]=ceildiv((upper[keep,None]*self.desc[k][keep]).max(axis=0),Q)
        return boxes,out

    def anchor(self,p,s):
        d=depths(p);dist=d[s];boxes,out=self.table(dist)
        if not boxes:return np.empty(0,dtype=np.int64)
        path={s};j=s
        while j:
            j=p[j];path.add(j)
        vals=[]
        for i in range(len(p)):
            j=i
            while j not in path:j=p[j]
            h=d[j];k=d[i]-h
            f=out[h,k]
            if h and k:f=np.minimum(f,self.power(self.chi,d[i]+1))
            vals.append(f)
        vals=np.asarray(vals)
        delta=[]
        for src in (0,s):
            av=np.sort(np.delete(vals,src,axis=0),axis=0)
            delta.append((-9*vals[src]-10*(av[-1]+av[-2])-7*av[-3]).max(axis=1))
        return np.maximum(*delta)

    def test(self,p):
        for s in sorted(range(1,len(p)),key=lambda i:-depths(p)[i]):
            delta=self.anchor(p,s)
            if np.any(delta<=0):return False,s,int(delta.min())
        return True,None,None


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--step",type=int,default=2)
    ap.add_argument("--rad",type=int,default=60)
    ap.add_argument("--z",type=int,default=30)
    ap.add_argument("--dirs",type=int,default=60)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--end",type=int)
    args=ap.parse_args();t=time.monotonic()
    g=Enclosure(args.size,args.step,args.rad,args.z,args.dirs)
    tab=trees(args.size);bad=[];fine=[]
    for i in range(args.start,min(len(tab),args.end or len(tab))):
        ok,s,v=g.test(parents(tab[i]))
        if ok:fine.append(i)
        else:bad.append([i,s,v])
    loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"lens-exact-{args.size}-{args.step}-{args.rad}-{args.z}-{args.dirs}-{args.start}.json"
    loc.write_text(json.dumps(dict(excluded=fine,remaining=bad)))
    print("integer exclusions",len(fine),"unresolved",len(bad),"seconds",round(time.monotonic()-t,1))

