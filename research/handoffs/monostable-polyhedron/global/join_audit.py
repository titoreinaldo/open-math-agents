"""Verify section exclusion by exact beta integration and a perturbation sandwich."""

import argparse
from fractions import Fraction as F
from math import comb
from section_depth import vertices
from shadow_norm import plane_data
from join_pencil import proof
from join_depth import triangulate


def triangle_probability(values,m,c):
    a,b,d=sorted(values)
    if not a<d:raise ValueError("constant directional score on a full-dimensional triangle")
    # Conditional on the weight u of the original section, the halfspace
    # keeps precisely the part above the threshold A/u+B.
    A=4*c/m;B=-c-A
    cuts={F(0),F(1)}
    for level in (a,b,d):
        if level>B:
            p=A/(level-B)
            if 0<p<1:cuts.add(p)
    xs=sorted(cuts);ans=F(0)
    for p,q in zip(xs,xs[1:]):
        v=A/((p+q)/2)+B
        if v>=d:continue
        if v<=a:poly=(0,0,1)
        elif v<b:
            den=(b-a)*(d-a);h=B-a
            poly=(-A*A/den,-2*A*h/den,1-h*h/den)
        else:
            den=(d-a)*(d-b);h=d-B
            poly=(A*A/den,-2*A*h/den,h*h/den)
        for i,k in enumerate(poly):
            if not k:continue
            for j in range(m):
                e=i+j+1
                ans+=k*((-1)**j)*comb(m-1,j)*(q**e-p**e)/e
    return ans*F(m*(m+1)*(m+2),2)


def integrate(q,w,c,m):
    total=F(0);area=F(0)
    for p,r in zip(q,q[1:]+q[:1]):
        v=p[0]*r[1]-p[1]*r[0];assert v>0
        total+=v*triangle_probability((F(0),sum(a*b for a,b in zip(w,p)),sum(a*b for a,b in zip(w,r))),m,c)
        area+=v
    return total/area


def test(d,w,c,m,control=False):
    q,_=vertices(d);tab=triangulate(d)
    orig=integrate(q,w,c,m);expected=F(m+2,m+4)**(m+2)
    assert orig==proof(tab,w,c,m)
    if control:
        assert orig>=expected;return
    assert orig<expected
    R=1/max(sum(map(abs,v)) for v in q)
    for k in range(1,80):
        eta=F(1,2**k)
        wp=tuple(z/(1-eta) for z in w)
        upper=integrate(q,wp,c,m)*((1+eta)/(1-eta))**2
        if upper<expected:break
    else:raise ArithmeticError("no open neighborhood verified")
    print("extra dimensions",m,"halfspace fraction",float(orig),"lower bound required",float(expected),
          "certified gap",float(expected-orig),"coordinate perturbations",float(R*eta),
          "perturbed gap",float(expected-upper),flush=True)
    return str(orig),str(expected),str(R*eta),str(upper)


if __name__=="__main__":
    import json
    from shadow_norm import root
    from geometry import reshetov
    rows=[];P=reshetov()
    for i,(w,m) in enumerate([((F(1),F(1,2)),8),((F(1),F(1,5)),16),((F(1),F(0)),24)]):
        d,_=plane_data(i);c=F(3,2)
        # A true centered 14-face example tests the same affine join.
        test([a[1:] for a in P.polar],w,c,m,True)
        rows.append(test(d,w,c,m))
    (root/".desk"/"global"/"join-exclusion-replay.json").write_text(json.dumps(rows))
