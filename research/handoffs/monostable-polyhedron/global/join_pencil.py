"""Use one repeated joining height, giving a stable exact halfspace formula in any dimension."""

import argparse
from fractions import Fraction as F
from math import cos,sin
from conic import np
from scipy.optimize import minimize
from join_depth import triangulate
from shadow_norm import plane_data


def fraction(x,t,m):
    a,b,c=x
    if a==b or a==c or b==c:
        from join_depth import fraction as divided
        return divided([a,b,c,*([t]*m)])
    ans=0
    for v,l,r in ((a,b,c),(b,a,c),(c,a,b)):
        if v>0:ans+=v**2*(v/(v-t))**m/((v-l)*(v-r))
    return ans


def proof(tab,w,c,m):
    t=-4*c/m
    return sum(area*fraction([w[0]*v[0]+w[1]*v[1]+c for v in tri],t,m) for tri,area in tab)/sum(a for tri,a in tab)


def best(tab,m,p):
    vv=np.array([v for t,a in tab for v in t],dtype=np.longdouble).reshape(-1,3,2)
    weights=np.array([a for t,a in tab],dtype=np.longdouble);weights/=weights.sum()
    def obj(y):
        th,zz=y;c=np.exp(zz);w=np.asarray([cos(th),sin(th)],dtype=np.longdouble)
        t=-4*c/m;x=vv@w+c
        y=np.roll(x,-1,axis=1);z=np.roll(x,1,axis=1);den=(x-y)*(x-z)
        if np.min(abs(den))<1.e-10:return float(weights@np.array([fraction(q,t,m) for q in x]))
        h=np.maximum(x,0.)
        return float(weights@((h*h*(h/(h-t))**m/den).sum(axis=1)))
    sol=minimize(obj,p,method="Nelder-Mead",options=dict(maxiter=120,xatol=2.e-8,fatol=1.e-12))
    th,z=sol.x;w=[F(round(t*10**5),10**5) for t in (cos(th),sin(th))]
    c=F(round(np.exp(z)*10**5),10**5);q=proof(tab,w,c,m);bound=F(m+2,m+4)**(m+2)
    print("extra dimensions",m,"halfspace fraction",float(q),"bound",float(bound),
          "margin",float(bound-q),"excluded",q<bound,"w",list(map(str,w)),"c",str(c),flush=True)
    return sol.x


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--id",type=int,default=2)
    ap.add_argument("--sizes",type=int,nargs="+",default=[2,4,6,8,12,16,24,32,64]);o=ap.parse_args()
    d,_=plane_data(o.id);tab=triangulate(d);p=[.12,0.]
    for m in o.sizes:p=best(tab,m,p)
