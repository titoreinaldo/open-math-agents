"""Intersect certified angular boxes with whole-tree Gram and ordered cap tests."""

import argparse
from itertools import combinations
import json
from pathlib import Path
import time
from fractions import Fraction as F

from gram_branch import Gram,sym,np
from lens_exact import Enclosure,Q,cosine,sinrange,ceildiv
from trees import depths,parents,trees


def arrays(grid,p,s):
    d=depths(p);dist=d[s];boxes,out=grid.table(dist);path={s};j=s
    while j:j=p[j];path.add(j)
    vals=[]
    for i in range(len(p)):
        j=i
        while j not in path:j=p[j]
        h=d[j];k=d[i]-h
        f=out[h,k]
        if h and k:f=np.minimum(f,grid.power(grid.chi,d[i]+1))
        vals.append(f)
    return boxes,np.asarray(vals)


def products(a,b,c,d):
    vv=[int(x)*int(y) for x in (a,b) for y in (c,d)]
    return min(vv)//Q,ceildiv(max(vv),Q)


def bounded(vals,mul):
    return min(mul*v for v in vals),max(mul*v for v in vals)


def box_params(box):
    sa,sb,rl,rh=box
    X=products(rl,rh,cosine(sb)[0],cosine(sa)[1])
    Y=products(rl,rh,*sinrange(sa,sb))
    D=products(rl,rh,rl,rh)
    return X,Y,D


def scores(vv,s):
    z=[]
    for i in (0,s):
        u=np.sort(np.delete(vv,i,axis=0),axis=0)
        z.extend((int(v),i,w) for w,v in enumerate(-9*vv[i]-10*(u[-1]+u[-2])-7*u[-3]))
    return sorted(z,reverse=True)


def options(grid,p,s,box,vv,record):
    score,src,ang=record;n=len(p)
    X,Y,D=box_params(box)
    M=1000
    xmid=sum(X)/(2*Q);ymid=sum(Y)/(2*Q)
    ca=float(grid.chi[ang]+grid.clo[ang])/(2*Q);si=float(grid.shi[ang]+grid.slo[ang])/(2*Q)
    if abs(ymid)<.001 and abs(si)>.1:return None
    B=round(M*si/max(.0001,ymid));A=round(M*ca-B*xmid)
    ux=bounded(X,B);uy=bounded(Y,B)
    dx=max(abs(A*Q+ux[0]-M*int(grid.chi[ang])),abs(A*Q+ux[1]-M*int(grid.clo[ang])))
    dy=max(abs(uy[0]-M*int(grid.shi[ang])),abs(uy[1]-M*int(grid.slo[ang])))
    E=ceildiv(dx+dy,M)
    upper=vv[:,ang].copy()+E
    lower=-vv[:,(ang+len(grid.chi)//2)%len(grid.chi)].copy()-E
    upper[0]=min(upper[0],ceildiv(A*Q+ux[1],M));lower[0]=max(lower[0],(A*Q+ux[0])//M)
    ax=bounded(X,A);bd=bounded(D,B)
    upper[s]=min(upper[s],ceildiv(ax[1]+bd[1],M));lower[s]=max(lower[s],(ax[0]+bd[0])//M)
    jj=[i for i in range(n) if i!=src];options=[]
    for a,b in combinations(jj,2):
        for c in jj:
            if c in (a,b):continue
            if 9*upper[src]+10*(upper[a]+upper[b])+7*upper[c]<0:continue
            if min(upper[a],upper[b])<lower[c]:continue
            if any(upper[c]<lower[k] for k in jj if k not in (a,b,c)):continue
            options.append((a,b,c))
    return (len(options),int(A),int(B),src,ang,int(E),options)


def bounds(g,s,box):
    e=g.I;n=g.n;X,Y,D=box_params(box);u=e[0];v=e[s]
    base=[sym(u,u+3*v)]+[sym(u,v-e[i]) for i in range(n) if i!=s]
    for m,(a,b) in ((sym(u,v),X),(sym(v,v),D)):
        base.extend([a*sym(u,u)-Q*m,Q*m-b*sym(u,u)])
    return base


def split(g,s,opts):
    count,A,B,src,ang,err,tri=opts;e=g.I;w=A*e[0]+B*e[s]
    for a,b,c in tri:
        form=[-sym(w,9*e[src]+10*e[a]+10*e[b]+7*e[c]),
              sym(w,e[c]-e[a]),sym(w,e[c]-e[b])]
        form.extend(sym(w,e[i]-e[c]) for i in range(g.n) if i not in (src,a,b,c))
        yield (a,b,c),form


def search(g,s,box,vv,grid,steps):
    base=bounds(g,s,box)
    cc,_,_=g.conic(base)
    if cc is not None:return {"direct":cc},0
    sc=scores(vv,s)
    if sc[0][0]>0:return {"lens":True},0
    choices=[]
    for rec in sc[:48]:
        o=options(grid,g.p,s,box,vv,rec)
        if o:choices.append(o)
    choices.sort(key=lambda t:(t[0],t[5]))
    total=0
    for opt in choices[:steps]:
        proof={};bad=0
        for tri,rows in split(g,s,opt):
            cc,_,_=g.conic(base+rows);total+=1
            if cc is None:bad+=1;break
            proof[",".join(map(str,tri))]=cc
        if not bad:return {"direction":opt[1:6],"branches":proof},total
    return None,total


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=45)
    ap.add_argument("--anchor",type=int,default=9);ap.add_argument("--steps",type=int,default=3)
    ap.add_argument("--start",type=int,default=0);ap.add_argument("--end",type=int)
    args=ap.parse_args();t=time.monotonic();p=parents(trees(args.size)[args.tree])
    s=args.anchor;g=Gram(p,"short");grid=Enclosure(args.size,2,60,30,60)
    if depths(p)[s]==0:raise ValueError("the minimizer cannot be the root")
    boxes,v=arrays(grid,p,s)
    direct=0;bad=[];record={};total=0
    for b in range(args.start,min(len(boxes),args.end or len(boxes))):
        vv=v[:,b,:]
        if scores(vv,s)[0][0]>0:direct+=1;continue
        cert,cost=search(g,s,boxes[b],vv,grid,args.steps);total+=cost
        if cert:record[b]=cert
        else:bad.append(b)
        if (len(record)+len(bad))%10==0:print("box",b,"lens",direct,"extra",len(record),"open",len(bad),
                                               "SDPs",total,"seconds",round(time.monotonic()-t,1),flush=True)
    loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"slice-{args.size}-{args.tree}-{s}-{args.start}.json"
    loc.write_text(json.dumps(dict(lens=direct,proved=record,open=bad)))
    print("tree",args.tree,"anchor",s,"lens",direct,"extra",len(record),"remaining",len(bad),
          "SDPs",total,"seconds",round(time.monotonic()-t,1),flush=True)

