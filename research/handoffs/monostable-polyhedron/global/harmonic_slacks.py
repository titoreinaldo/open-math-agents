"""Exact one-dimensional localization and supporting planes for face overlap."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb


def localization_check():
    # KLS Corollary 2.4 preserves E(f/A-g/B)=0 and any strict failure
    # of E(min(f,g)-B*f/(A+B))>=0. On a segment the nonnegative
    # affine functions of prescribed mean have their slope extrema
    # at a zero at one endpoint. The minimum is concave in both slopes.
    # For opposing zeros, divide both functions by their common height
    # at the crossing z. They become t/z and (1-t)/(1-z).
    from numpy.polynomial import Polynomial as P
    q=P([F(0),F(1)])
    for d in (2,3):
        coeff=[F(comb(d-1,h))*q**h for h in range(d)]
        N=sum(c*F(1,h+1) for h,c in enumerate(coeff))
        M=sum(c*F(1,h+2) for h,c in enumerate(coeff))
        # Integral of t^h times the height-one tent is
        # (1+z+...+z^h)/((h+1)(h+2)), including endpoint limits.
        tent=[sum(coeff[h]*F(1,(h+1)*(h+2)) for h in range(k,d)) for k in range(d)]
        product=[q*0 for _ in range(d+1)]
        for i,c in enumerate(tent):
            product[i]+=c*M
            product[i+1]+=c*(N-2*M)
        product[0]-=M*(N-M)
        assert all(t==0 for t in product[0].coef)
        assert all(t==0 for t in sum(product).coef)
        # After dividing by z(1-z), the quotient has degree <=1 in z:
        # certify its two endpoint values are polynomials positive in q.
        for v in (product[1],-sum(i*t for i,t in enumerate(product))):
            assert all(t>=0 for t in v.coef) and any(t>0 for t in v.coef)
        # A nonnegative concave, piecewise affine function is a positive
        # mixture of tents. The normalized tent density moves right in
        # likelihood-ratio order as its peak moves right. Thus two opposite
        # endpoint tents minimize the overlap for arbitrary concave functions.
        # For a product with one affine factor, its mean under a normalized
        # tent varies monotonically with the peak. KLS 2.2 reduces the
        # product inequality E(fg) >= (2/3)E(f)E(g) to the same endpoints.
        M2=sum(c*F(1,h+3) for h,c in enumerate(coeff))
        product_bound=3*(M-M2)*N-2*M*(N-M)
        assert all(t>=0 for t in product_bound.coef)
    return True


def harmonic(x,y):
    return x*y/(x+y) if x+y else F(0)


@lru_cache(maxsize=2048)
def planes(lx,ux,ly,uy,grid=30,scale=1000):
    # Supermodularity: the lower convex hull on a rectangle has the
    # anti-diagonal as its crease. Concavity extends each plane below
    # the graph throughout the entire rectangle.
    lx,ux,ly,uy=[F(int(v),grid) for v in (lx,ux,ly,uy)]
    if lx==ux or ly==uy:return []
    out=[]
    for x,y,xx,yy in ((lx,ly,ux,uy),(ux,uy,lx,ly)):
        base=harmonic(x,y)
        a=(harmonic(xx,y)-base)/(xx-x)
        b=(harmonic(x,yy)-base)/(yy-y)
        c=base-x*a-y*b
        assert min(harmonic(i,j)-a*i-b*j-c for i in (lx,ux) for j in (ly,uy))>=0
        out.append(tuple(int(t*scale//1) for t in (a,b,c)))
    return tuple(out)


def contact_ranges(U,precision,s):
    import numpy as np
    n,W=U.shape;half=W//2
    L=-np.roll(U,half,axis=1)
    low=np.zeros((n,n),dtype=int);high=np.full((n,n),120,dtype=int)
    for w in range(W):
        for j in range(n):
            if L[j,w]<=0:continue
            if not ((j==0 and w==half) or (j==s and w==0) or
                    L[j,w]>=max(int(U[k,w]) for k in range(n) if k!=j)):continue
            for k in range(n):
                vals=[F(int(z),int(p)) for z in (L[k,w],U[k,w]) for p in (L[j,w],U[j,w])]
                # The planar centroid divides every width in a 2:1 ratio
                # at worst. One point on face j is w/<a_j,w>.
                low[j,k]=max(low[j,k],int(10*(1-max(vals))//1))
                high[j,k]=min(high[j,k],int(-(-10*(9-min(vals))//1)))
    return low,high


def face_overlap_rows(H,S,j,i,k,z,add,low,high):
    # H, S and B below have all been scaled by 1/3.
    add([(z,54),(S[j,i],-27),(S[j,k],-27)],-10)
    for a,b,c in planes(low[j,i],high[j,i],low[j,k],high[j,k]):
        add([(z,1000),(S[j,i],-a),(S[j,k],-b),(H[j],-c)])


if __name__=="__main__":
    print("verified exact localization polynomials for dimensions two and three",localization_check())
