"""Use the quadratic divergence identities in all directions of a meridional fan."""

import argparse
from itertools import combinations_with_replacement
from math import gcd
import gzip
import json
import time
from covariance import Covariance
from grouped import GroupBounds
from joint_cones import storecone
from lens_exact import Enclosure,ceildiv
from strong_moment import solve
from trees import trees,parents


class MixedTransport(Covariance):
    def __init__(self,parent,src,rays,extra,s,probes,flux=True):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;one=self.at[0,0];H=[v*d+one for v in self.H]
        self.mixcols={}
        ids=[-1,*range(n)];pairs=list(combinations_with_replacement(ids,2))
        def direct(terms,eq=False):
            acc={}
            for idx,c in terms:
                if idx is not None:acc[idx]=acc.get(idx,0)+c
            return self.add({k:v for k,v in acc.items() if v},0,0 if eq else None)
        def val(j,k,l):
            if k>l:k,l=l,k
            if l<0:return [(H[j],1)]
            if k<0:return [(col,c) for col,c in [(H[j],1),(self.allS[j,l],-1)] if col is not None]
            return [(self.TT[j]+self.at[k,l],1)]
        def simple(j,t,k,l):
            if k>l:k,l=l,k
            return self.mixcols[t,j,k,l]
        if flux:
            for t in (0,s):
                for j in range(n):
                    for k,l in pairs:
                        z=self.mixcols[t,j,k,l]=self.width;self.width+=1;self.column_bounds.append(7)
                        v=self.at[t,j]
                        if l<0:direct([(z,1),(self.H[j]*d+v,-1)],True)
                        elif k<0 and (l in self.S or l==j):
                            block=self.S[l][j] if l in self.S else None
                            direct([(z,1),(self.H[j]*d+v,-1),(None if block is None else block*d+v,1)],True)
                        if k==j or l==j:
                            other=k if l==j else l
                            if other==j:other=-1
                            direct([(z,1),(simple(j,t,-1,other),-1)],True)
                for k,l in pairs:
                    row=[(simple(j,t,k,l),1) for j in range(n)]
                    if k<0<=l:row.append((self.at[t,l],-1))
                    direct(row,True)
        # A nonnegative product of two support slacks on any face furnishes
        # a nonnegative transport with vector mean given by its divergence.
        fs=[]
        for k in range(n):
            for l in range(k,n):
                for a,b in ((1,-1),(3,1)):
                    for c,e in ((1,-1),(3,1)):
                        if k==l and a>c:continue
                        fs.append((k,l,a,b,c,e))
        for j in range(n):
            for k,l,a,b,c,e in fs:
                direct([(idx,t*coef) for i,h,t in ((-1,-1,a*c),(-1,k,b*c),(-1,l,a*e),(k,l,b*e))
                        for idx,coef in val(j,i,h)])
        for A,B,raw in probes:
            # Scale down the discovery rows outwards before solving them.
            den=20;u=[ceildiv(int(x)*den,1000) for x in raw]
            g=gcd(den,*u);u=[z//g for z in u];den//=g
            high=max(u);assert high>0
            def point(i,j):
                if i==-1 and j==-1:return [(one,15*high)]
                if i==-1:return [(self.at[0,j],den*A),(self.at[s,j],den*B)]
                return [(self.Y+self.at[i,j],high)]
            storecone(self,ids,point)
            for j in range(n):
                if not flux:continue
                def bound(i,h):
                    return [(v,cf*u[j]) for v,cf in val(j,i,h)]+[
                        (simple(j,t,i,h),-den*c) for t,c in ((0,A),(s,B)) if c]
                if (abs(A)+abs(B))==1:storecone(self,ids,bound)
                for k,l,a,b,c,e in fs:
                    # The scalar (u_j-den v.a_j) is nonnegative, as is
                    # (a+b a_k.x)(c+e a_l.x) pointwise on the face.
                    direct([(ix,t*cf) for i,h,t in ((-1,-1,a*c),(-1,k,b*c),(-1,l,a*e),(k,l,b*e))
                            for ix,cf in bound(i,h)])
            if not flux:
                for k,l,a,b,c,e in fs:
                    row=[(ix,u[j]*t*cf) for j in range(n) for i,h,t in (
                        (-1,-1,a*c),(-1,k,b*c),(-1,l,a*e),(k,l,b*e)) for ix,cf in val(j,i,h)]
                    for t,v in ((0,A),(s,B)):
                        row.extend([(self.at[t,k],-den*v*b*c),(self.at[t,l],-den*v*a*e)])
                    direct(row)
        self.array()


def directions(rows,n,s):
    out={}
    for r in rows:
        if len(r)!=3:continue
        (v,h,k),(a,i,j),(b,t,l)=r
        if h or k or i or t!=s or j!=l or a%1000 or b%1000:continue
        out.setdefault((-a//1000,-b//1000),{})[j]=v
    return [(a,b,[u[j] for j in range(n)]) for (a,b),u in out.items() if len(u)==n]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=109)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--part",default="")
    ap.add_argument("--seconds",type=int,default=25);ap.add_argument("--probes",type=int,default=8)
    ap.add_argument("--flux",action="store_true");o=ap.parse_args();n=o.size;s=o.anchor
    p=parents(trees(n)[o.tree]);g=GroupBounds(Enclosure(n),p,s);cells=g.open
    if not cells:print("angular tests exclude this anchor");raise SystemExit
    for bit in o.part:cells=g.halves(cells)[int(bit)]
    rows=g.rows(cells,o.probes)
    q=MixedTransport(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+rows,
                     s,directions(rows,n,s),o.flux)
    tm=time.monotonic();st,cert=solve(q,n,o.seconds,"scs")
    print("tree",o.tree,"mark",s,"part",o.part,"boxes",len(cells),"status",st,
          "certified",bool(cert),"seconds",round(time.monotonic()-tm,1),flush=True)
    if cert:
        from check_strong import verify,root
        print("replayed integer gap",verify(q,cert,n),flush=True)
        name=f"mixed-{n}-{o.tree}-{s}-{o.part}-{o.probes}-{o.flux}.json.gz"
        with gzip.open(root/".desk"/"global"/name,"wt",encoding="utf-8") as file:
            json.dump(dict(cells=cells,cert=cert),file,separators=(",",":"))
