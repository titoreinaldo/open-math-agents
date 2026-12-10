"""Support-plane variations give linear cuts on opposite facet shadows."""

from fractions import Fraction as F
from math import lcm
import argparse
from pathlib import Path
import sys
import numpy as np


def lines(c,x,mmax):
    """Affine minorants of 2m/3-(c+x)m/[3(2m+c)] on [0,mmax]."""
    if not c:return [(F(2,3),-x/6)]
    if mmax<=0:return []
    def fun(t):
        return F(2,3)*t-(c+x)*t/(3*(2*t+c))
    if c+x<0:return [(fun(mmax)/mmax,F(0))]
    result=[]
    for r in (F(0),F(1,4),F(1,2),F(1)):
        t=mmax*r
        slope=F(2,3)-(c+x)*c/(3*(2*t+c)**2)
        result.append((slope,fun(t)-slope*t))
    return result


def shadow_rows(up,H,S,put,precision,levels):
    n,W=up.shape;half=W//2
    for w in range(W):
        u=up[:,w];lo=-up[:,(w+half)%W]
        for den in levels:
            c=F(0) if den==0 else F(precision,den)
            # Use integer coordinate units for the truncated projection.
            if c.denominator!=1:continue
            c0=int(c);U=np.maximum(0,u-c0);L=np.maximum(0,lo-c0)
            mmax=F(precision-c0,2)
            for k,nu in S.items():
                for T,factor,uk in ((nu,1,F(int(u[k]))),(4*H-nu,3,-F(int(lo[k]),3))):
                    for a,b in lines(c,uk,mmax):
                        den0=lcm(a.denominator,b.denominator)
                        # Round the slope down to a fixed denominator if the
                        # exact tangent would lead to oversized row entries.
                        # m >= 0 makes the weaker line valid.
                        if den0>10**5:
                            a=F((a*1000).__floor__(),1000);b=F((b*1000).__floor__(),1000)
                            den0=lcm(a.denominator,b.denominator)
                        x=int(a*den0)*factor
                        put(den0*(U@T)-x*((L if a>=0 else U)@H),int(b*den0)*factor)


def control():
    root=Path(__file__).resolve().parents[1]
    sys.path.insert(0,str(root))
    from geometry import dot,cross,subtract,planar_hull,reshetov
    P=reshetov();a=P.polar;n=len(a)
    H=[];S=[]
    for j in range(n):
        face=[subtract(v,P.centroid) for v in planar_hull(P.facets[j],a[j])]
        b=face[0];m=F(0);sx=[F(0)]*n
        for d,e in zip(face[1:-1],face[2:]):
            w=abs(dot(b,cross(d,e)))/P.volume6;m+=3*w
            for k in range(n):sx[k]+=w*(3-dot(a[k],b)-dot(a[k],d)-dot(a[k],e))
        H.append(m);S.append(sx)
    ws=[*a]
    for i in range(n):
        for j in range(i):
            ws.append(subtract(a[i],a[j]))
    count=0;least=F(100)
    for w in ws:
        x=[dot(w,v) for v in a];scale=max(map(abs,x));x=[v/scale for v in x]
        ordered=sorted(set(x));cuts=ordered+[(l+r)/2 for l,r in zip(ordered,ordered[1:])]+[F(0)]
        for c in cuts:
            pos=[max(t-c,0) for t in x];neg=[max(c-t,0) for t in x]
            hp=dot(H,pos);hm=dot(H,neg)
            if not hp or not hm:continue
            for k in range(n):
                col=[row[k] for row in S]
                val=dot(col,pos)/hp+dot(col,neg)/hm
                assert val>=F(4,3) and val<=4
                least=min(least,val);count+=1
    return count,least


if __name__=="__main__":
    count,minval=control()
    print("exact thresholded shadow ratios",count,"minimum",float(minval),flush=True)
