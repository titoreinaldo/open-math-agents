"""Outer convex hulls for facet mass, exact support width and centroid variance."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from conic import np
from scipy.spatial import ConvexHull

SCALE=24000


def floor(x):return int(x.numerator//x.denominator)
def ceil(x):return -floor(-x)


def frustum(d,t):
    # Positive Bernstein coefficients for f(u)=[t(1-u)+(1-t)u]^(d-1).
    # At t=0,1 the endpoint expressions use the polynomial convention 0^0=1.
    v=[t**(d-1-k)*(1-t)**k for k in range(d)];mass=sum(v)
    mean=sum((k+1)*p for k,p in enumerate(v))/((d+1)*mass)
    second=sum((k+1)*(k+2)*p for k,p in enumerate(v))/((d+1)*(d+2)*mass)
    return mean,second,d*t**(d-1)/mass


@lru_cache(maxsize=2)
def walls(d):
    assert d in (3,4)
    nt=64;nw=64;info=[frustum(d,F(k,nt)) for k in range(nt+1)];boxes=[]
    for h in range(nw):
        l=F(4,3)+F(8*h,3*nw);u=l+F(8,3*nw)
        for k in range(nt):
            yr,rr,_=info[k];yl,_,zh=info[k+1]
            assert yl<=yr
            if d==3:
                if yl>1/l or yr<1/u:continue
                b=l-1
                ylo=max(F(1,15),(3-2*b+3*b*b)/40)
                yhi=min(F(3,5),u*u*rr-1)
                z=min(F(3,4),zh/l)
            else:
                ylo=max(F(-1,3),l*yl-1);yhi=min(F(3,5),u*yr-1)
                z=min(F(10,9),zh/l,F(4,5)/(1+ylo))
            if ylo>yhi:continue
            boxes.append([floor(SCALE*l/4),ceil(SCALE*u/4),floor(SCALE*(1+ylo)/2),
                          ceil(SCALE*(1+yhi)/2),ceil(SCALE*z/3)])
    z=np.array(boxes,dtype=np.int64)
    corners=np.vstack([z[:,[i,j,4]] for i in (0,1) for j in (2,3)])
    corners=np.unique(corners,axis=0)
    pts=np.vstack([corners,np.c_[corners[:,:2],np.zeros(len(corners),dtype=int)]])
    hull=ConvexHull(pts);out=set()
    for x,y,z0,c in hull.equations:
        if z0<-1.e-7:continue
        q=np.array([x,y,max(0.,z0)])
        coeff=tuple(map(int,np.rint(48*q/max(abs(q)))))
        g=gcd(*coeff);A,B,C=(h//g for h in coeff)
        if sum(v!=0 for v in (A,B,C))<2:continue
        bound=int((corners@np.array([A,B,C],dtype=np.int64)).max())
        out.add((A,B,C,bound))
    return sorted(out)


if __name__=="__main__":
    for d in (3,4):print("dimension",d,"outward integer supporting planes",len(walls(d)),flush=True)
