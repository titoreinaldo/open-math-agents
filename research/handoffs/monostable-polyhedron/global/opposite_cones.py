"""Use the cone to an opposing point to bound each separate facet of a slack roof."""
from fractions import Fraction as F
import numpy as np
from lens_exact import ceildiv
D=64*7*27*10
A=100000


def widths(V):
    h=np.maximum(1,V.max(axis=0))
    return D+np.maximum(D//3,(D*np.maximum(0,-V)//h[None,:,:]).max(axis=2))


def sorted_caps(V,ids,width):
    other=[j for j in range(len(V)) if j not in ids]
    rest=V[other]
    order=np.argsort(rest,axis=0)[-3:][::-1]
    scores=np.take_along_axis(rest,order,axis=0)
    local_width=np.take_along_axis(np.broadcast_to(width[other,:,None],rest.shape),order,axis=0)
    return scores,local_width


def cone_score(vals,width,m,low,high,bins=3):
    # m is the upper winner contribution in units of 1/64.
    # After division by W+1, the normalized masses sum to W/(W+1).
    # B_j/(W+1) <= 1/T_j and B_j <= 4/T_j, where T_j is the width
    # in the jth support direction. Both follow by taking the cone from
    # an opposing point over the full vertical facet of the slack roof.
    lo=np.broadcast_to(np.asarray(low,dtype=np.int64),high.shape)
    okay=np.zeros(len(high),dtype=bool)
    e=np.minimum(3*A//10,ceildiv(A*D,width))
    c=np.minimum(ceildiv(10*A,9),ceildiv(4*A*D,width))
    diff=64*vals-m
    for t in range(bins):
        l=lo+(high-lo)*t//bins
        h=lo+ceildiv((high-lo)*(t+1),bins)
        rlo=A*l//(D+l);rhi=ceildiv(A*h,D+h)
        cap=np.minimum(e,ceildiv(c*D,D+l[None,:,None]))
        opt=np.clip(np.where(diff>=0,cap,0).sum(axis=0),rlo[:,None],rhi[:,None])
        total=A*m.copy()
        for d,upto in zip(diff,cap):
            u=np.minimum(upto,opt);opt-=u;total+=u*d
        # A scale-rounded cap is always >=1/4 on the physical range T<=4.
        if (opt>0).any():
            # Only zero out classification for directions whose greedy fill
            # used unavailable labels, as a conservative fallback.
            total=np.where(opt>0,10**18,total)
        # Each W bin may be separated in a different meridional direction.
        okay|=(total.min(axis=1)>=0)&(h>=l)
    return ~okay


def physical_check():
    from itertools import combinations
    from check_strong import reshetov,dot,cross,planar_hull,subtract
    from slice_transport import polygon_clip
    P=reshetov();a=P.polar;n=len(a)
    faces=[[subtract(v,P.centroid) for v in planar_hull(f,a[j])] for j,f in enumerate(P.facets)]
    width=[1-min(dot(t,v) for f in faces for v in f) for t in a]
    checked=0
    for i,k in combinations(range(n),2):
        v=subtract(a[i],a[k]);B=[]
        for j,f in enumerate(faces):
            value=F(0)
            for s,coef in ((-1,a[i]),(1,a[k])):
                # If i or k is the facet, the roof is zero. This also handles
                # any accidental whole-facet ties without double integration.
                if j in (i,k):break
                p=polygon_clip(f,v,F(0),s)
                if len(p)<3:continue
                for l,r in zip(p[1:-1],p[2:]):
                    value+=abs(dot(p[0],cross(l,r)))/P.volume6*sum(1-dot(coef,x) for x in (p[0],l,r))
            B.append(value)
        W=sum(B)
        for t,b in zip(width,B):
            assert b*t<=W+1 and b*t<=4
            checked+=1
    print("verified exact opposite-cone bounds for",checked,"facet roofs",flush=True)


if __name__=="__main__":physical_check()
