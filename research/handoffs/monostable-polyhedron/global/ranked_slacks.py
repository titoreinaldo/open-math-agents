"""Exact divergence transports for the rankings of a selected collection of face supports."""

import argparse
from fractions import Fraction as F
import gzip
from itertools import combinations,permutations
import json
from math import gcd,lcm
from grouped import GroupBounds
from lens_exact import Enclosure
from mixed_transport import directions
from strong_moment import Physical,solve
from trees import trees,parents


class Ranking(Physical):
    def __init__(self,parent,src,rays,extra,group,s,probes):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;o=self.at[0,0];H=self.H;self.group=group
        m=len(group);end=(1<<m)-1
        self.base_group_count=len(self.psd);self.column_bounds=[2]*self.width
        def add(vals,eq=False):
            acc={}
            for i,c in vals:
                if i is not None:acc[i]=acc.get(i,0)+F(c)
            den=lcm(*(c.denominator for c in acc.values()))
            a={i:int(c*den) for i,c in acc.items() if c}
            if not a:return
            g=gcd(*a.values());self.add({i:c//g for i,c in a.items()},0,0 if eq else None)
        def block():
            b=self.width//d;self.width+=d;self.column_bounds.extend([1]*d)
            self.psd.append([(1,b)])
            for row in self.comparisons:self.tensor([(1,b)],row)
            self.terms([(1,b,o)]);return b
        def atom(cap):
            v=self.width;self.width+=1;self.column_bounds.append(cap);return v
        def edges(T):return [i for i in range(m) if not T>>i&1]
        def incoming(T):return [(T^(1<<i),i) for i in range(m) if T>>i&1]
        self.prob=prob={(T,i):block() for T in range(end) for i in edges(T)}
        for T in range(end):
            for ix in range(d):
                vals=[(prob[T,i]*d+ix,1) for i in edges(T)]
                if T:vals.extend((prob[e]*d+ix,-1) for e in incoming(T))
                else:vals.append((ix,-1))
                add(vals,True)
        self.onface=P={};self.gap=C={};self.hat=W={}
        for j in range(n):
            known=group.index(j) if j in group else -1
            allow=lambda T,i:known<0 or (T==0 and i==known) or bool(T>>known&1)
            off={self.at[j,t]:t for t in range(n)}
            local=[row for row in self.comparisons if all(h==o or h in off for h,c in row)]
            for T in range(end):
                for i in edges(T):
                    if allow(T,i):
                        v=P[j,T,i]=atom(1);add([(v,1)])
                row=[(P.get((j,T,i)),1) for i in edges(T)]
                if T:row.extend((P.get((j,*e)),-1) for e in incoming(T))
                else:row.append((H[j]*d+o,-1))
                add(row,True)
                if (T and (known<0 or T>>known&1)) or (T==0 and known<0):
                    cap=3;v=C[j,T]=atom(cap);add([(v,1)])
                    if T:add([(P.get((j,T,i)),4) for i in edges(T)]+[(v,-1)])
                    else:add([(H[j]*d+o,4),(v,-1)])
                    for t in range(n):
                        z=W[j,T,t]=atom(cap);add([(v,1),(z,-1)]);add([(v,1),(z,1)])
                        if self.at[j,t]==o:add([(v,1),(z,-1)],True)
                    for row in local:add([(v if h==o else W[j,T,off[h]],c) for h,c in row])
            for t in range(-1,n):
                ix=o if t<0 else self.at[j,t]
                val=lambda T:C.get((j,T)) if t<0 else W.get((j,T,t))
                for i,k in enumerate(group):
                    terms=[(val(T),1) for T in range(end) if not T>>i&1]
                    if k in self.S:
                        b=self.S[k][j];add(terms+[(None if b is None else b*d+ix,-1)],True)
                    elif t<0:
                        add([(o,10)]+[(v,-9*c) for v,c in terms])
                if t<0:add([(H[j]*d+o,4)]+[(val(T),-1) for T in range(end)])
        for (T,i),b in prob.items():
            add([(b*d+o,-3)]+[(P.get((j,T,i)),1) for j in range(n)],True)
        for T in range(end):
            for t in range(n):
                vals=[(W.get((j,T,t)),1) for j in range(n)]
                vals.extend((prob[T,i]*d+self.at[group[i],t],1) for i in edges(T))
                if T:vals.extend((prob[mask,i]*d+self.at[group[i],t],-1) for mask,i in incoming(T))
                add(vals,True)
        bds={(a,b):z for a,b,z in probes}
        for i,k in combinations(range(m),2):
            # In a uniformly sampled point the first of these two in the
            # descending score order wins their central halfspace.
            alpha=[(prob[T,i]*d+o,1) for T in range(end) if not (T>>i&1 or T>>k&1)]
            add([(o,-27)]+[(x,64*c) for x,c in alpha])
            add([(o,37)]+[(x,-64*c) for x,c in alpha])
            mass=[(C.get((j,T)),1) for j in range(n) for T in range(end) if not (T>>i&1 or T>>k&1)]
            add(mass+[(o,-1)])
            wp=wm=F(0)
            for (A,B),u in bds.items():
                v=bds.get((-A,-B))
                if v is None or max(u)<=0:continue
                wp=max(wp,F(-v[group[i]]-u[group[k]],max(u)))
                wm=max(wm,F(-v[group[k]]-u[group[i]],max(u)))
            add([(o,3)]+[(v,-1) for v,c in mass]+[(v,-wp) for v,c in alpha])
            add([(o,3-wm)]+[(v,-1) for v,c in mass]+[(v,wm) for v,c in alpha])
        self.array()


def control(group_size):
    from box_centroid import root
    from geometry import dot,cross,subtract,planar_hull,reshetov
    from slice_transport import polygon_clip
    body=reshetov();a0=body.polar;st=body.statuses().index("stable");n=len(a0)
    order=[st];pp={st:None};prev=[st]
    while len(order)<n:
        nex=[]
        for j in range(n):
            if j in order:continue
            k=max(prev,key=lambda i:dot(a0[i],a0[j]))
            if dot(a0[k],a0[j])>dot(a0[j],a0[j]):pp[j]=k;nex.append(j)
        assert nex;order.extend(nex);prev=nex
    p=tuple(-1 if j==st else order.index(pp[j]) for j in order)
    a=[a0[j] for j in order];s=min(range(n),key=lambda j:dot(a[0],a[j]))
    group=list(dict.fromkeys([0,s,1,p[s],*range(n)]))[:group_size]
    rays=[([-1]+[0]*(n-1),s)];gg=GroupBounds(Enclosure(n),p,s);rows=gg.rows(gg.open,6)
    q=Ranking(p,[0,s],rays,[[(-1,0,0),(-3,0,s)]]+rows,group,s,directions(rows,n,s))
    n=q.n;m=len(group);end=(1<<m)-1;norm=dot(a[0],a[0]);X=[[dot(x,y)/norm for y in a] for x in a]
    H=[];S=[]
    fc={c:F(0) for c in q.onface};gap={c:F(0) for c in q.gap}
    pr={e:F(0) for e in q.prob}
    for j in range(n):
        face=[subtract(x,body.centroid) for x in planar_hull(body.facets[order[j]],a[j])]
        w=[abs(dot(face[0],cross(l,r)))/body.volume6 for l,r in zip(face[1:-1],face[2:])]
        H.append(3*sum(w));S.append([sum(v*(3-dot(t,face[0])-dot(t,l)-dot(t,r))
                    for v,l,r in zip(w,face[1:-1],face[2:])) for t in a])
        for perm in permutations(range(m)):
            if j in group and group[perm[0]]!=j:continue
            f=face
            for i,k in zip(perm,perm[1:]):
                f=polygon_clip(f,subtract(a[group[k]],a[group[i]]),0,1)
                if len(f)<3:break
            if len(f)<3:continue
            w=[3*abs(dot(f[0],cross(l,r)))/body.volume6 for l,r in zip(f[1:-1],f[2:])]
            h=sum(w,F(0))
            if not h:continue
            mu=[sum(v*(dot(x,f[0])+dot(x,l)+dot(x,r))/3 for v,l,r in zip(w,f[1:-1],f[2:])) for x in a]
            if j not in group:gap[j,0]+=h-mu[group[perm[0]]]
            T=0
            for pos,i in enumerate(perm):
                fc[j,T,i]+=h;pr[T,i]+=h/3;T|=1<<i
                if T!=end:gap[j,T]+=mu[group[i]]-mu[group[perm[pos+1]]]
    base=[F(1)]+H+[S[j][k] for k in q.sources for j in range(n) if k!=j]
    block={j:v for j,v in enumerate(base)}
    block.update({v:pr[e] for e,v in q.prob.items()});values=[F(0)]*q.width
    for b,v in block.items():
        for h,(i,j) in enumerate(q.pair):values[b*q.d+h]=v*X[i][j]
    for e,v in q.onface.items():values[v]=fc[e]
    for e,v in q.gap.items():values[v]=gap[e]
    for (j,T,i),v in q.hat.items():values[v]=gap[j,T]*X[i][j]
    den=lcm(*(v.denominator for v in values));vv=[int(v*den) for v in values]
    assert all(abs(v)<=h*den for v,h in zip(vv,q.column_bounds,strict=True))
    assert all(sum(c*block[b] for c,b in grp)>=0 for grp in q.psd)
    M=q.matrix
    for j,lo in enumerate(q.lo):
        v=sum(int(M.data[h])*vv[M.indices[h]] for h in range(M.indptr[j],M.indptr[j+1]))
        assert v>=den*lo and (q.hi[j] is None or v==q.hi[j]*den),(j,q.hi[j])
    print("verified exact ranking regions for",m,"normals;",len(q.lo),"rows;",len(q.psd),"PSD factors",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=109)
    ap.add_argument("--anchor",type=int,default=8);ap.add_argument("--part",default="")
    ap.add_argument("--seconds",type=int,default=35);ap.add_argument("--probes",type=int,default=8)
    ap.add_argument("--group",type=int,nargs="+");ap.add_argument("--count",type=int,default=4)
    ap.add_argument("--control",action="store_true");o=ap.parse_args()
    if o.control:control(o.count);raise SystemExit
    n=o.size;s=o.anchor;p=parents(trees(n)[o.tree]);g=GroupBounds(Enclosure(n),p,s);cells=g.open
    if not cells:print("angularly impossible");raise SystemExit
    for bit in o.part:cells=g.halves(cells)[int(bit)]
    rows=g.rows(cells,o.probes);group=o.group or list(dict.fromkeys([0,s,1,p[s],*range(n)]))[:o.count]
    q=Ranking(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+rows,group,s,directions(rows,n,s))
    st,cert=solve(q,n,o.seconds,"scs")
    print("tree",o.tree,"mark",s,"group",group,"part",o.part,"boxes",len(cells),"status",st,"certified",bool(cert),flush=True)
    if cert:
        from check_strong import root,verify
        print("replayed integer gap",verify(q,cert,n),flush=True)
        loc=root/".desk"/"global"/f"ranking-{n}-{o.tree}-{s}-{o.part}-{o.probes}-{group}.json.gz"
        with gzip.open(loc,"wt",encoding="utf-8") as file:json.dump(dict(cells=cells,cert=cert),file,separators=(",",":"))
