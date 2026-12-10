"""Independent exact replay using polynomial integrals on each side of the mode."""
from fractions import Fraction as F
import json
from pathlib import Path
from audit_subsets import verify
from lens_exact import Enclosure
from slice_gram import arrays
from trees import trees,parents


def call(a,b,t):
    top=(b-a)/2;answer=F(0)
    for left,right,slope,offset in ((-b,top,1,b),(top,a,-1,a)):
        if left==right or t>=right:continue
        lo=max(t,left);h=right;cut=right-left
        # Integral of (x-t)(slope*x+offset)^2.
        s2=slope*slope;so=2*slope*offset;oo=offset*offset
        poly=[-t*oo,oo-t*so,so-t*s2,s2]
        answer+=F(3,(a+b)*cut*cut)*sum(c*(h**(k+1)-lo**(k+1))/(k+1) for k,c in enumerate(poly))
    return answer


def sharp_support(sp,sm,lo,hi):
    if not sp+sm:return F(0)
    a=max(sp,sm/3);b=max(sm,sp/3)
    # Match the screening grid with *weaker* endpoints if needed, while
    # directly integrating the larger actual inner double cone for the bound.
    D=64*7*27*10;A=int(sp*D)//1;B=int(sm*D)//1
    s=max(A,B);r=F((192*min(A,B))//max(1,s),192)
    widths={a+b,F(s,D)*(1+max(r,F(1,3)))}
    result=max(lo*a,(1-hi)*b)
    for w in widths:
        for i in (-8,-4,-2,-1,0,1,2,4,8):
            t=w*F(i,40);alpha=lo if t>0 else hi
            result=max(result,4*(call(a,b,t)+alpha*t-3*t*t/(2*(a+b))))
    return result


if __name__=="__main__":
    base=Path(__file__).resolve().parents[1]/".desk"/"global";G=Enclosure(10);table=trees(10)
    total=0;new=0
    for a,b in ((0,50),(50,100),(100,152)):
        pack=json.loads((base/f"tent-caps-10-None-None-{a}-{b}.json").read_text())
        old=json.loads((base/f"subset-caps-10-None-None-{a}-{b}.json").read_text())["cells"]
        assert not pack["closed"]
        for key,proof in pack["cells"].items():
            assert set(old[key])<=set(proof)
            if not proof:continue
            t,s=map(int,key.split(","));_,V=arrays(G,parents(table[t]),s)
            for cell,ids in proof.items():
                assert len(ids)==2
                assert verify(V[:,int(cell)],ids,sharp_support),(key,cell)
                total+=1;new+=cell not in old[key]
    print("independently verified",total,"angular exclusions with exact piecewise cubic integrals;",new,"additional",flush=True)
