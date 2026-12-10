"""Maximize several simultaneous normal scores over a shared rooted blocker tree."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path
import time
import numpy as np
from grouped import GroupBounds
from lens_exact import Enclosure,Q,cosine,ceildiv
from trees import trees,parents

NEG=-10**12


def folded(a):
    a=F(a)%2
    return min(a,2-a)


def phirange(a,b):
    v=[folded(a),folded(b)]
    for k in range(a.__ceil__(),b.__floor__()+1):v.append(folded(k))
    return min(v),max(v)


class PathGrid:
    def __init__(self,angles=36,radii=30):
        self.A=angles;self.R=radii;A=angles;R=radii
        self.cos=np.array([cosine(F(j,A)) for j in range(A+1)],dtype=np.int64)
        self.sin=np.array([cosine(F(1,2)-F(j,A)) for j in range(A+1)],dtype=np.int64)
        self.rlo=np.arange(R,dtype=np.int64)*Q//R
        self.rhi=ceildiv(np.arange(1,R+1,dtype=np.int64)*Q,R)
        self.xlo=np.minimum(self.cos[1:,0,None]*self.rlo,self.cos[1:,0,None]*self.rhi)//Q
        self.xhi=ceildiv(np.maximum(self.cos[:-1,1,None]*self.rlo,self.cos[:-1,1,None]*self.rhi),Q)
        self.yhi=ceildiv(np.maximum(self.sin[1:,1],self.sin[:-1,1])[:,None]*self.rhi,Q)
        if A%2:self.yhi[A//2]=self.rhi
        a=np.arange(A);gap=np.maximum(0,abs(a[:,None]-a)-1)
        lim=ceildiv(self.cos[gap,1][:,None,:]*self.rhi[None,:,None],Q)
        self.trans=np.searchsorted(self.rlo,lim,side="right")-1
        self.invalid=self.trans<0;self.trans=np.maximum(self.trans,0)
        self.pick=np.broadcast_to(np.arange(A),(A,R,A))

    def message(self,a):
        # A child chooses an angle bin and a radius up to the parent cap.
        pref=np.maximum.accumulate(a,axis=2)
        return np.where(self.invalid,NEG,pref[:,self.pick,self.trans]).max(axis=-1)

    def inputs(self,g,p,s,boxes,V,w):
        n=len(p);W=V.shape[1];half=W//2;A=self.A;R=self.R;ang=F(w-half,half)
        loc=[phirange(l-ang,h-ang) for l,h,rl,rh in boxes]
        sphi=(min(l for l,h in loc),max(h for l,h in loc));sr=[min(v[2] for v in boxes),max(v[3] for v in boxes)]
        valid=[];upper=[]
        # x and y denote components in the meridional plane along the test
        # direction and its 90-degree rotation. A third component is allowed.
        probe=(np.arange(W)-w+half)%W
        ca=g.clo[probe];si=g.slo[probe];err=g.chi[probe]-ca+g.shi[probe]-si
        for i in range(n):
            x0=np.maximum(self.xlo,-V[i,(w+half)%W]);x1=np.minimum(self.xhi,V[i,w])
            y0=-self.yhi.copy();y1=self.yhi.copy()
            for h in range(0,W,max(1,W//40)):
                if si[h]==0:continue
                room=Q*(V[i,h]+err[h])-np.minimum(ca[h]*x0,ca[h]*x1)
                if si[h]>0:y1=np.minimum(y1,ceildiv(room,si[h]))
                else:y0=np.maximum(y0,room//si[h])
            for h in range(0,W,max(1,W//40)):
                if ca[h]==0:continue
                room=Q*(V[i,h]+err[h])-np.minimum(si[h]*y0,si[h]*y1)
                if ca[h]>0:x1=np.minimum(x1,ceildiv(room,ca[h]))
                else:x0=np.maximum(x0,room//ca[h])
            vu=(x0<=x1)&(y0<=y1)
            if i in (0,s):
                l,h=(folded(ang),folded(ang)) if i==0 else sphi
                rl,rh=(Q,Q) if i==0 else sr
                ok=np.array([F(j,A)<=h and F(j+1,A)>=l for j in range(A)])[:,None]
                vu&=ok&(self.rhi>=rl)&(self.rlo<=rh)
            valid.append(vu);upper.append(x1)
        return np.array(valid),np.array(upper)

    def bound(self,p,valid,upper,source):
        if source<0:keys=[(j,0) for j in range(5)];coeff=(1,0);want=(4,0)
        else:keys=[(j,k) for j in range(3) for k in range(2)];coeff=(10,7);want=(2,1)
        ix={r:i for i,r in enumerate(keys)};children=[[] for _ in p]
        for j,h in enumerate(p[1:],1):children[h].append(j)
        values={}
        joins={v:[(ix[j,k],ix[v[0]-j,v[1]-k]) for j,k in keys if j<=v[0] and k<=v[1]] for v in keys}
        for j in range(len(p)-1,-1,-1):
            a=np.full((len(keys),self.A,self.R),NEG,dtype=np.int64)
            a[0]=9*upper[j] if j==source else 0
            if j!=source:
                for v,c in zip(((1,0),(0,1)),coeff):
                    if v in ix:a[ix[v]]=c*upper[j]
            a=np.where(valid[j],a,NEG)
            for child in children[j]:
                b=values.pop(child)
                a=np.stack([np.maximum.reduce([a[u]+b[t] for u,t in joins[k]]) for k in keys])
            values[j]=self.message(a) if j else a
        return int(values[0][ix[want]].max())


def ranked(V):
    n,w=V.shape;rows=[(int(m),-1,x) for x,m in enumerate(np.sort(V,axis=0)[-4:].sum(axis=0))]
    for i in range(n):
        best=np.sort(np.delete(V,i,axis=0),axis=0)[-3:]
        raw=9*V[i]+7*best[0]+10*best[1]+10*best[2]
        rows.extend((int(m),i,x) for x,m in enumerate(raw))
    return sorted(rows,key=lambda h:h[0]/(4 if h[1]==-1 else 36))


def search(o):
    n=o.size;pg=PathGrid(o.angles,o.radii);t0=time.monotonic();g=Enclosure(n)
    base=Path(__file__).resolve().parents[1]/".desk"/"global";table=trees(n)
    todo=[(o.tree,[(o.anchor,None)])] if o.tree is not None else [(t,parts) for _,t,parts in
         json.loads((base/"rank-open-cases.json").read_text())[o.start:o.end]]
    results={};wholelist=[];solves=0
    for t,marks in todo:
        p=parents(table[t]);whole=True
        for s,_ in marks:
            if not whole and not o.full:break
            gg=GroupBounds(g,p,s)
            ids=gg.open
            if not ids:continue
            if o.cell is not None:ids=[o.cell]
            for bit in o.part:ids=gg.halves(ids)[int(bit)]
            treework=[(ids,"",0)]
            while treework:
                ids,key,level=treework.pop();V=gg.V[:,ids].max(axis=1);boxes=[gg.box[j] for j in ids]
                cache={};rejected=False;best=None
                for _,src,w in ranked(V)[:o.probes]:
                    if w not in cache:cache[w]=pg.inputs(g,p,s,boxes,V,w)
                    up=pg.bound(p,*cache[w],src);solves+=1
                    if best is None or up/(4 if src<0 else 36)<best[0]:best=(up/(4 if src<0 else 36),src,w,up)
                    if up<0:
                        results.setdefault(f"{t},{s}",[]).append(dict(cells=ids,source=src,direction=w,bound=up));rejected=True;break
                if o.verbose:print("group",t,s,key,"cells",len(ids),"best normalized upper",best,flush=True)
                if not rejected:
                    if level<o.level and len(ids)>1:
                        for k,sub in enumerate(gg.halves(ids)):treework.append((sub,key+str(k),level+1))
                    else:
                        whole=False
                        if not o.full:break
        if whole:wholelist.append(t)
        count=sum(len(r["cells"]) for z in results.values() for r in z)
        print("tree",t,"all tested groups",whole,"excluded marked cells",count,"joint optimizations",solves,
              "seconds",round(time.monotonic()-t0,1),flush=True)
        f=base/f"joint-path-{n}-{o.tree}-{o.anchor}-{o.start}-{o.end}-{o.level}-{o.angles}-{o.radii}-{o.probes}.json"
        f.write_text(json.dumps(dict(results=results,whole=wholelist)))
    return results


def control():
    from check_strong import reshetov,dot
    from math import sqrt,acos,pi
    P=reshetov();a0=P.polar;n=len(a0);rt=P.statuses().index("stable")
    order=[rt];par={rt:None};prev=[rt]
    while len(order)<n:
        nex=[]
        for j in range(n):
            if j in order:continue
            v=max(prev,key=lambda k:dot(a0[j],a0[k]))
            if dot(a0[j],a0[v])>dot(a0[j],a0[j]):par[j]=v;nex.append(j)
        assert nex;order.extend(nex);prev=nex
    p=tuple(-1 if i==rt else order.index(par[i]) for i in order)
    a=[a0[i] for i in order];norm=dot(a[0],a[0]);s=min(range(n),key=lambda j:dot(a[0],a[j]))
    g=Enclosure(n);gg=GroupBounds(g,p,s);pg=PathGrid(36,30);rho=sqrt(float(dot(a[s],a[s])/norm))
    phi=acos(float(dot(a[0],a[s])/norm)/rho)/pi
    b=next(j for j,(l,h,r0,r1) in enumerate(gg.box) if float(l)<=phi<=float(h) and r0<=rho*Q<=r1)
    vv=gg.V[:,b];probes=ranked(vv)[:24]
    for base,src,w in probes:
        valid,upper=pg.inputs(g,p,s,[gg.box[b]],vv,w)
        value=pg.bound(p,valid,upper,src);assert value>=0,(src,w,value)
    print("verified simultaneous path bounds on the known 14-face example for",len(probes),"probes",flush=True)


if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("--size",type=int,default=10)
    a.add_argument("--tree",type=int);a.add_argument("--anchor",type=int);a.add_argument("--cell",type=int)
    a.add_argument("--start",type=int,default=0);a.add_argument("--end",type=int,default=10)
    a.add_argument("--part",default="");a.add_argument("--level",type=int,default=1);a.add_argument("--probes",type=int,default=12)
    a.add_argument("--angles",type=int,default=36);a.add_argument("--radii",type=int,default=30)
    a.add_argument("--full",action="store_true");a.add_argument("--verbose",action="store_true")
    a.add_argument("--control",action="store_true");o=a.parse_args()
    if o.control:control()
    else:search(o)
