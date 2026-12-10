"""Verify the additional pair/triple witnesses with unrounded rational mass breakpoints."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from lens_exact import Enclosure
from slice_gram import arrays
from trees import trees,parents
from harmonic_slacks import localization_check


def verify(V,ids,sharp_fn=None):
    n,w=V.shape;h=V.max(axis=0);half=w//2
    if h.min()<=0:return True
    def support(i,k):
        diff=-np.roll(V[i],half)-V[k];q=int(np.argmax(diff/h))
        return max(F(0),F(int(diff[q]),int(h[q])))
    r=len(ids)
    if r==2:
        i,k=ids;sp=support(i,k);sm=support(k,i)
        if max(sp,sm)>4:return True
        cuts=[(F(t,64),F(t+2,64)) for t in range(27,37,2)]
    else:
        sharp=F(0)
        for i,k in combinations(ids,2):
            sp=support(i,k);sm=support(k,i)
            if max(sp,sm)>4:return True
            sharp=max(sharp,F(27,64)*max(sp,sm),sp*sm/(sp+sm) if sp+sm else 0)
        cuts=[(0,0)]
    vals=np.sort(V[[j for j in range(n) if j not in ids]],axis=0)[-3:][::-1]
    own=np.sort(V[list(ids)],axis=0)[::-1]
    Wlo=F(4,r)-1
    for lb,ub in cuts:
        if r==2:
            i,k=ids;Whi=3-max(lb*sp,(1-ub)*sm,sharp_fn(sp,sm,lb,ub) if sharp_fn else 0)
            mix=np.maximum(float(lb)*V[i]+float(1-lb)*V[k],float(ub)*V[i]+float(1-ub)*V[k])
        else:
            Whi=3-sharp;mix=(37*own[0]+27*own[1])/64.
        if Whi<Wlo:continue
        candidates=sorted({Wlo,Whi}|{v for v in (F(3,7),F(3,2),F(73,27)) if Wlo<v<Whi})
        weights=[]
        for ww in candidates:
            cap=min(F(10,9),F(3,10)*(1+ww))
            ww0=ww
            row=[]
            for h0 in range(3):
                val=min(cap,ww);row.append(val);ww-=val
            assert ww==0 and sum(row)==ww0
            weights.append(row)
        z=np.max(np.asarray(weights,float)@vals,axis=0)+mix;u=int(np.argmin(z))
        if r==2:extra=max(a*int(V[i,u])+(1-a)*int(V[k,u]) for a in (lb,ub))
        else:extra=F(37*int(own[0,u])+27*int(own[1,u]),64)
        upper=max(sum(x*int(y) for x,y in zip(row,vals[:,u])) for row in weights)+extra
        if upper>=0:return False
    return True


def main():
    assert localization_check()
    base=Path(__file__).resolve().parents[1]/".desk"/"global"
    G=Enclosure(10);table=trees(10);seen=set();triples=0
    for a,b in ((0,50),(50,100),(100,152)):
        pack=json.loads((base/f"subset-caps-10-None-None-{a}-{b}.json").read_text())
        assert not pack["closed"]
        for key,proof in pack["cells"].items():
            if not proof:continue
            t,s=map(int,key.split(","));_,V=arrays(G,parents(table[t]),s)
            for k,ids in proof.items():
                assert (key,k) not in seen;seen.add((key,k))
                assert verify(V[:,int(k)],ids),(key,k,ids)
                triples+=len(ids)==3
    assert len(seen)==486
    print("verified rational witnesses for",len(seen),"cells, including",triples,"using three labels",flush=True)


if __name__=="__main__":main()
