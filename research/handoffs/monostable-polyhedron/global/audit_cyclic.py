"""Independent rational audit of the four-orbit axial moment contradiction."""
from fractions import Fraction as R
from functools import cache
from math import factorial


def inv_atan(x):
    terms=[(-1)**k*R(1,(2*k+1)*x**(2*k+1)) for k in range(13)]
    return sum(terms[:-1]),sum(terms)


al,au=inv_atan(5);bl,bu=inv_atan(239)
P=R(31415926,10**7);T=R(31415927,10**7)
assert 3<P<16*al-4*bu<=16*au-4*bl<T and R(21,4)**2>27


@cache
def cos(x):
    if x>R(1,2):
        l,h=cos(1-x);return -h,-l
    if x==R(1,2):return R(0),R(0)
    if x<0:return cos(-x)
    def part(y,k):return sum((-1)**i*y**(2*i)/factorial(2*i) for i in range(k+1))
    return part(T*x,7),part(P*x,6)


def cage(n):
    c=cos(R(1,5))[1]
    assert c**5 < R(5,14)
    out=[]
    for j in (1,2,3,4):
        ranges=[]
        for i in range(n):
            l,u=R(i,n),R(i+1,n)
            forward=max(R(0),cos(l/j)[1])**j
            backward=max(R(0),cos((1-u)/(5-j))[1])**(5-j)
            if 3*forward*backward<1:continue
            r=(1/(3*backward),forward)
            cl,ch=cos(u)[0],cos(l)[1]
            vals=[x*t for x in r for t in (cl,ch)]
            sl=min(cos(R(1,2)-l)[0],cos(R(1,2)-u)[0])
            sh=max(cos(R(1,2)-l)[1],cos(R(1,2)-u)[1]) if not l<=R(1,2)<=u else R(1)
            # Round once to a 10,000th before integration.
            D=10000
            ranges.append((R((D*min(vals))//1,D),R(-(-D*max(vals)//1),D),
                           R((D*r[0]*max(R(0),sl))//1,D),R(-(-D*r[1]*sh//1),D)))
        assert ranges;out.append(ranges)
    return out


def verify(n=45,m=12):
    ranges=cage(n);plus=minus=R(0)
    for k in range(m):
        l,u=R(k,m),R(k+1,m);v,w=R(14,5)*l,R(14,5)*u
        maxrad=[]
        for orbit in ranges:
            if all(bl>0 for _,_,bl,_ in orbit):
                maxrad.append(max((1-min(l*h0,u*h0))/bl for h0,h1,bl,bh in orbit))
        plus+=R(21,8)*min(maxrad)**2*(u*u-l*l)
        minrad=min(max(R(0),1+min(v*h0,w*h0))/bh for orbit in ranges for h0,h1,bl,bh in orbit if bh>0)
        minus+=R(3,2)*minrad**2*(w*w-v*v)
    assert plus < R(36,5) and minus > R(17,2),(float(plus),float(minus))
    assert plus-minus < -1
    print("axial first moment < -1 with root normalization; positive <",R(36,5),"negative magnitude >",R(17,2),
          "independent rational estimates",round(float(plus),6),round(float(minus),6))
    return plus,minus


if __name__=="__main__":verify()

