"""Condition each pairwise slack transport on rays that land on a known facet."""
from fractions import Fraction as F
import numpy as np
from lens_exact import ceildiv
from marginal_order import primitive,lower_support


def contacts(U,opp,s):
    n,w=U.shape;result=[[] for _ in range(n)]
    for h in range(w):
        for j in range(n):
            l=-int(opp[j,h]);u=int(U[j,h])
            if l<=0:continue
            if (j,h) not in ((0,w//2),(s,0)) and l<max(U[k,h] for k in range(n) if k!=j):continue
            result[j].append((h,l,u))
    return result


def conditional(H,S,B,prob,measure,facets,U,opp,i,k,sp,sm,add):
    scale=30
    for j,cc in enumerate(facets):
        if not cc or j in (i,k):continue
        low=-120;high=120
        for w,l,h in cc:
            l0=-int(opp[i,w])-int(U[k,w]);h0=int(U[i,w])+int(opp[k,w])
            low=max(low,min((scale*l0)//x for x in (l,h)))
            high=min(high,max(ceildiv(scale*h0,x) for x in (l,h)))
        # Signed tests against the expected distance on a uniform polygon:
        # Pr(radius<t)=t^2 about the known point, E(boundary)=(3c-q)/2.
        # Its two signs give a sharp convex-order lower bound on E_F |U|.
        for a,b in ((1,4),(1,2),(2,3),(3,4),(7,8)):
            norm=scale*b**3;lam=2*a*a*(b-a);nu=scale*(2*a**3-b**3)
            for sign,point in ((1,low),(-1,high)):
                add([(S[j,i],norm+sign*nu),(S[j,k],norm-sign*nu),
                     (B[j,i,k],-2*norm),(H[j],-sign*lam*point)])
    # Exact directional double-cone bound for the full-body marginal,
    # including the probability alpha as a variable in the LP.
    a,b=lower_support(F(sp,1000),F(sm,1000))
    if a+b:
        scale=60000
        for j in (-8,-4,-2,-1,0,1,2,4,8):
            t=F(round((a+b)*F(j,40)*60),60)
            bound=3-4*primitive(a,b,t)+6*t*t/(a+b)
            add([(h,-3*scale) for h in measure]+[(prob,-int(4*scale*t))],-int(-(-scale*bound//1)))


def opposing(H,S,B,measure,raw_widths,i,k,add):
    for j,T in enumerate(raw_widths):
        if j in (i,k):continue
        z=B[j,i,k]
        add([(z,-3*T)]+[(v,3000) for v in measure],-1000)
        # Integrating the jth and kth roof above the vertical face also
        # yields individually valid bounds on the two ordinary slack weights.
        for h in (i,k):add([(S[j,h],-3*T)],-4000)
