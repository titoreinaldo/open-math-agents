"""Probe section-depth inequalities after joins with an arbitrary simplex."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
import time
from conic import np
from scipy.optimize import differential_evolution
from section_depth import vertices,area2
from shadow_norm import plane_data


def fraction(levels):
    # Hermite divided differences of x_+^k give the part of a k-simplex
    # at or above the cutting plane. Repeated heights use exact derivatives.
    from math import comb
    x=sorted(levels);k=len(x)-1;v=[max(0,t)**k for t in x]
    for j in range(1,k+1):
        v=[(v[i+1]-v[i])/(x[i+j]-x[i]) if x[i+j]!=x[i] else
           (comb(k,j)*x[i]**(k-j) if x[i]>0 else 0) for i in range(len(x)-j)]
    return v[0]


def triangulate(d):
    q,_=vertices(d);b=q[0];data=[]
    for v,z in zip(q[1:-1],q[2:]):
        T=(b,v,z);w=area2(list(T));assert w>0
        data.append((T,w))
    return data


def exact(tab,w,h):
    c=-sum(h,F(0))/4
    return sum(a*fraction([*(c+u[0]*w[0]+u[1]*w[1] for u in tri),*h]) for tri,a in tab)/sum(a for tri,a in tab)


def explore(tab,m,seed):
    spans=np.array([list(tri) for tri,w in tab],dtype=np.longdouble)
    weights=np.array([w for tri,w in tab],dtype=np.longdouble);weights/=weights.sum()
    def obj(y):
        a,*t=y;w=np.array([np.cos(a),np.sin(a)],dtype=np.longdouble)
        t=np.array(t,dtype=np.longdouble);x=spans@w-t.sum()/4
        v=np.c_[x,np.tile(t,(len(x),1))]
        ids=np.triu_indices(3+m,1)
        if np.min(abs(v[:,ids[0]]-v[:,ids[1]]))<1.e-5:return float(weights@np.array([fraction(z) for z in v]))
        D=v[:,:,None]-v[:,None,:];i=np.arange(m+3);D[:,i,i]=1.
        vals=(np.maximum(0,v)**(m+2)/D.prod(axis=2)).sum(axis=1)
        if min(vals)<-1.e-7 or max(vals)>1+1.e-7:return 1.
        return float(weights@vals)
    out=differential_evolution(obj,[(-np.pi,np.pi)]+[(-7.,7.)]*m,seed=seed,
                               popsize=9,maxiter=85,tol=5.e-6,polish=True)
    v=out.x
    w=[F(round(t*10**5),10**5) for t in [np.cos(v[0]),np.sin(v[0])]]
    h=[F(round(t*10**5),10**5) for t in v[1:]]
    q=exact(tab,w,h);bound=F(m+2,m+4)**(m+2)
    print("added simplex vertices",m,"halfspace fraction",float(q),"required",float(bound),
          "exclusion",q<bound,"angles/heights",np.round(v,4),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--id",type=int,default=2)
    ap.add_argument("--max",type=int,default=5);o=ap.parse_args();d,_=plane_data(o.id)
    tab=triangulate(d)
    for m in range(o.max+1):explore(tab,m,61363+m)
