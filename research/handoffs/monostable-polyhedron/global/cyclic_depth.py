"""Axial first-moment obstruction for a monostable solid with threefold rotations."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from lens_exact import Q,check_pi,cosine,sinrange,ceildiv


def power_upper(c,k):
    return min(Q,ceildiv(max(0,c)**k,Q**(k-1)))


def envelopes(angles):
    ring=[]
    for i in range(1,5):
        boxes=[]
        for k in range(angles):
            l=F(k,angles);h=F(k+1,angles)
            first=power_upper(cosine(l/i)[1],i)
            last=power_upper(cosine((1-h)/(5-i))[1],5-i)
            if 3*first*last<Q*Q or not last:continue
            rl=Q*Q//(3*last);rh=first
            cl=cosine(h)[0];ch=cosine(l)[1];sl,sh=sinrange(l,h)
            z0=min(rl*cl,rh*cl)//Q;z1=ceildiv(max(rl*ch,rh*ch),Q)
            b0=rl*max(sl,0)//Q;b1=ceildiv(rh*sh,Q)
            boxes.append((z0,z1,b0,b1))
        assert boxes;ring.append(boxes)
    return ring


def upper_moment(angles,levels):
    check_pi();rings=envelopes(angles);area3=F(21,4)
    dmax=F(power_upper(cosine(F(1,5))[1],5),Q)
    B=1/dmax;positive=negative=F(0);per=[]
    assert dmax<F(5,14)
    # The disk bound uses pi > 3, and an equilateral triangle of unit
    # inradius has area 3 sqrt(3) < 21/4. The proof uses no floating point.
    for sign,ext in ((1,F(1)),(-1,B)):
        for t in range(levels):
            x0=ext*t/levels;x1=ext*(t+1)/levels
            z0,z1=(x0,x1) if sign>0 else (-x1,-x0)
            if sign<0:
                low=F(10000)
                for boxes in rings:
                    for h0,h1,b0,b1 in boxes:
                        if not b1:continue
                        num=Q-max(z*h for z in (z0,z1) for h in (h0,h1))
                        low=min(low,max(F(0),num)/b1)
                negative+=3*low**2*(x1*x1-x0*x0)/2;per.append(low)
            else:
                high=F(10000)
                for boxes in rings:
                    up=F(0)
                    for h0,h1,b0,b1 in boxes:
                        if b0<=0:up=None;break
                        num=Q-min(z*h for z in (z0,z1) for h in (h0,h1))
                        up=max(up,num/b0)
                    if up is not None:high=min(high,up)
                assert high<10000
                positive+=area3*high**2*(x1*x1-x0*x0)/2
    return positive,negative,rings


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--angles",type=int,default=90);p.add_argument("--levels",type=int,default=24)
    args=p.parse_args();u,l,r=upper_moment(args.angles,args.levels)
    print("axial positive moment upper",float(u),"negative magnitude lower",float(l),"difference",float(u-l),"negative certified",u<l,flush=True)
    for k,b in enumerate(r,1):
        print("orbit",k,"axial range",min(z[0] for z in b)/Q,max(z[1] for z in b)/Q,
              "transverse norm range",min(z[2] for z in b)/Q,max(z[3] for z in b)/Q)

