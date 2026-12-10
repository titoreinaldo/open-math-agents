"""Sharp convex-order lower marginal for a centered 3-dimensional convex body."""
from fractions import Fraction as F
from functools import lru_cache
import numpy as np


def lower_support(a,b):
    # Every actual centered support pair dominates these two numbers.
    return max(a,b/3),max(b,a/3)


def primitive(a,b,t):
    # Calls C(t)=E(U-t)_+ for the normalized squared tent with mean zero.
    a,b=lower_support(F(a),F(b));t=F(t)
    if a+b==0:return max(-t,F(0))
    if t>=a:return F(0)
    if t<=-b:return -t
    peak=(b-a)/2
    if t>=peak:return (a-t)**4/(4*(a+b)*(a-peak)**2)
    return -t+(b+t)**4/(4*(a+b)*(b+peak)**2)


def cap_loss(a,b,low,high):
    # Four times E(U_+). The marginal density is at most 3/(a+b).
    # C(t) <= C(0)-t Pr(U>0)+3t^2/(2(a+b)) for either sign of t.
    a,b=lower_support(F(a),F(b))
    if not a+b:return F(0)
    gain=max(low*a,(1-high)*b,4*primitive(a,b,0))
    for k in (-8,-4,-2,-1,1,2,4,8):
        t=(a+b)*F(k,40)
        alpha=low if t>0 else high
        gain=max(gain,4*(primitive(a,b,t)+t*alpha-3*t*t/(2*(a+b))))
    return gain


@lru_cache(maxsize=1)
def table():
    # r=min(a,b)/max(a,b). For each pair, shorten the smaller support
    # to the next grid point below it. Convex-order monotonicity on nested
    # centered support intervals makes the resulting bound valid.
    N=192;unit=1000000;out=np.empty((2,5,N+1),dtype=np.int64)
    for k in range(N+1):
        for flip in range(2):
            a,b=(F(k,N),F(1)) if flip else (F(1),F(k,N))
            for h,al in enumerate(range(27,37,2)):
                out[flip,h,k]=int(unit*cap_loss(a,b,F(al,64),F(al+2,64))//1)
    return out


def losses(a,b):
    s=np.maximum(a,b);idx=np.minimum(a,b)*192//np.maximum(1,s)
    flip=(a<b).astype(np.int64)
    return np.array([s*table()[flip,h,idx]//1000000 for h in range(5)])


def checks():
    # Independently integrate the endpoint tents and a non-affine marginal,
    # including a square frustum and all facet-pair directions of Reshetov.
    from itertools import combinations
    from check_strong import reshetov,dot,cross,planar_hull,subtract
    from slice_transport import polygon_clip
    P=reshetov();a0=P.polar
    faces=[[subtract(v,P.centroid) for v in planar_hull(face,a0[j])] for j,face in enumerate(P.facets)]
    wmore=[(1,0,0),(0,1,0),(0,0,1)]+[subtract(a0[i],a0[k]) for i,k in combinations(range(len(a0)),2)]
    checks=0
    for w in wmore:
        if not any(w):continue
        allvals=[dot(w,v) for f in faces for v in f];a=max(allvals);b=-min(allvals)
        # Exact integrals above each meridional cut by tetrahedralizing its faces.
        def volume_and_call(t):
            t=F(t);polys=[polygon_clip(f,w,t,-1) for f in faces]
            vtx={v for f in polys for v in f if dot(w,v)==t}
            polys.append(planar_hull(vtx,w) if len(vtx)>=3 else [])
            pts=[v for poly in polys for v in poly]
            if not pts:return F(0),F(0)
            q=tuple(sum(v[i] for v in pts)/len(pts) for i in range(3));volume=moment=F(0)
            for poly in polys:
                if len(poly)<3:continue
                for l,r in zip(poly[1:-1],poly[2:]):
                    wt=abs(dot(subtract(poly[0],q),cross(subtract(l,q),subtract(r,q))))/P.volume6
                    volume+=wt;moment+=wt*(sum(dot(w,v) for v in (q,poly[0],l,r))/4-t)
            return volume,moment
        alpha,zero=volume_and_call(0)
        assert cap_loss(a,b,alpha,alpha)<=4*zero
        assert F(27,64)<=alpha<=F(37,64)
        variance=F(0)
        for f in faces:
            for l,r in zip(f[1:-1],f[2:]):
                s0,s1,s2=(dot(w,v) for v in (f[0],l,r))
                variance+=abs(dot(f[0],cross(l,r)))/P.volume6*((s0+s1+s2)**2+s0*s0+s1*s1+s2*s2)/20
        assert 40*variance>=3*(a*a+b*b)-2*a*b
        for k in (-2,-1,0,1,2):
            t=(a+b)*F(k,10);v,c=volume_and_call(t)
            assert c>=primitive(a,b,t)
            assert c<=zero-alpha*t+3*t*t/(2*(a+b))
            checks+=1
    print("verified exact marginal variance, call and half-mass bounds in",len(wmore),"directions and",checks,"cuts",flush=True)


if __name__=="__main__":checks()
