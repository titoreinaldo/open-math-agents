"""Transport both the volume and the first moment of every slice between parallel planes."""

import argparse
from fractions import Fraction as F
import gzip
import json
from math import gcd,lcm
from grouped import GroupBounds
from lens_exact import Enclosure
from strong_moment import Physical,solve
from trees import trees,parents


class Slabs(Physical):
    def __init__(self,parent,src,rays,extra,k,knots,safe,rank=True):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;o=self.at[0,0];H=self.H;S=self.S[k]
        self.base_group_count=len(self.psd);self.column_bounds=[2]*self.width
        self.k=k;self.knots=knots;self.vb={};self.rho={};self.fv={};self.fg={}
        def add(terms,eq=False):
            acc={}
            for ix,c in terms:
                if ix is not None:acc[ix]=acc.get(ix,0)+F(c)
            den=lcm(*(c.denominator for c in acc.values()))
            acc={i:int(v*den) for i,v in acc.items() if v}
            if not acc:return
            div=gcd(*acc.values());self.add({i:v//div for i,v in acc.items()},0,0 if eq else None)
        def block(cap):
            v=self.width//d;self.width+=d;self.column_bounds.extend([cap]*d)
            if rank:self.psd.append([(1,v)])
            for row in self.comparisons:self.tensor([(1,v)],row)
            self.terms([(1,v,o)]);return v
        B=len(knots)-1
        for b in range(B):
            for e in (0,1):self.vb[b,e]=block(1)
        for t in knots[1:-1]:self.rho[t]=block(3)
        def scalar():
            x=self.width;self.width+=1;self.column_bounds.append(1);return x
        for j in range(n):
            off={self.at[i,j]:i for i in range(n)}
            local=[row for row in self.comparisons if all(h==o or h in off for h,c in row)]
            allow=[(B-1,1)] if j==k else list(self.vb)
            for b,e in allow:
                z=self.fv[j,b,e]=scalar();add([(z,1)])
                vec=[]
                for i in range(n):
                    h=self.fg[j,b,e,i]=scalar();vec.append(h)
                    add([(z,1),(h,1)]);add([(z,1),(h,-1)])
                    if self.at[i,j]==o:add([(z,1),(h,-1)],True)
                for row in local:add([(z if h==o else vec[off[h]],c) for h,c in row])
            for i in range(-1,n):
                ix=o if i<0 else self.at[i,j]
                def fv(b,e):return self.fv[j,b,e] if i<0 else self.fg[j,b,e,i]
                add([(fv(b,e),1) for b,e in allow]+[(H[j]*d+ix,-1)],True)
                add([(fv(b,e),knots[b+e]) for b,e in allow]+[(H[j]*d+ix,-1),
                     (None if S[j] is None else S[j]*d+ix,1)],True)
        def den(t,ix):
            v=self.rho.get(t)
            return v*d+ix if v is not None else None
        for ix in range(d):
            add([(v*d+ix,1) for v in self.vb.values()]+[(ix,-1)],True)
            add([(v*d+ix,knots[b+e]) for (b,e),v in self.vb.items()],True)
        for b,(l,h) in enumerate(zip(knots,knots[1:])):
            for power in (0,1):
                row=[]
                for j in range(n):
                    for e in (0,1):row.append((self.fv.get((j,b,e)),knots[b+e]**power))
                row.extend([(self.vb[b,e]*d+o,-(3+power)*knots[b+e]**power) for e in (0,1)])
                row.extend([(den(l,o),-l**(power+1)),(den(h,o),h**(power+1))])
                add(row,True)
                for i in range(n):
                    ix=self.at[k,i]
                    row=[(self.fg.get((j,b,e,i)),knots[b+e]**power) for j in range(n) for e in (0,1)]
                    if power:row.extend((self.vb[b,e]*d+ix,-1) for e in (0,1))
                    row.extend([(den(l,ix),-l**power),(den(h,ix),h**power)])
                    add(row,True)
        # From the origin the positive and negative pieces are unions of
        # whole cones over the truncated patches. Grünbaum in dimension 3.
        pos=[v for (b,e),v in self.vb.items() if knots[b]>=0]
        self.terms([(-27,0,o)]+[(64,v,o) for v in pos])
        self.terms([(37,0,o)]+[(-64,v,o) for v in pos])
        # sqrt(area) is concave on the actual support of the marginal.
        # An exterior density is used only as a zero endpoint at a support
        # minimum; the true one-sided endpoint there would only strengthen
        # these lower bounds. The endpoint at one is the k-th facet.
        def shape(t):return H[k] if t==1 else self.rho.get(t)
        valid=[z for z in knots if z>=-safe and shape(z) is not None]
        for f,l in enumerate(valid):
            for h in valid[f+1:]:
                span=h-l
                inside=[t for t in valid if l<t<h]
                for t in inside:
                    v=(t-l)/span
                    add([(shape(t)*d+o,1),(shape(l)*d+o,-(1-v)**2),(shape(h)*d+o,-v*v)])
                cover=[b for b in range(B) if l<=knots[b] and knots[b+1]<=h]
                terms=[(self.vb[b,e]*d+o,3) for b in cover for e in (0,1)]
                add(terms+[(shape(l)*d+o,-span),(shape(h)*d+o,-span)])
                # Integrate the same pair of squared linear lower tents
                # against the nonnegative distances to either end.
                for side in (0,1):
                    wt=lambda t:(t-l if not side else h-t)
                    add([(self.vb[b,e]*d+o,12*wt(knots[b+e])) for b in cover for e in (0,1)]+
                        [(shape(l)*d+o,-span**2*(1 if not side else 3)),
                         (shape(h)*d+o,-span**2*(3 if not side else 1))])
        self.array()


def polygon_clip(poly,a,t,side):
    from geometry import dot
    pts=[]
    for p,r in zip(poly,poly[1:]+poly[:1]):
        v=side*(dot(a,p)-t);w=side*(dot(a,r)-t)
        if v<=0:pts.append(p)
        if v*w<0:pts.append(tuple((v*y-w*x)/(v-w) for x,y in zip(p,r)))
    return pts


def values(q,body,order):
    from box_centroid import clip
    from geometry import dot,cross,subtract,planar_hull
    n=q.n;k=q.k;a=[body.polar[j] for j in order];ak=a[k];B=len(q.knots)-1
    faces=[[subtract(x,body.centroid) for x in planar_hull(body.facets[j],a[i])] for i,j in enumerate(order)]
    norm=dot(a[0],a[0]);X=[[dot(x,y)/norm for y in a] for x in a]
    H=[];S=[]
    for j,face in enumerate(faces):
        w=[abs(dot(face[0],cross(l,r)))/body.volume6 for l,r in zip(face[1:-1],face[2:])]
        H.append(3*sum(w))
        S.append([sum(v*(3-dot(t,face[0])-dot(t,l)-dot(t,r)) for v,l,r in zip(w,face[1:-1],face[2:])) for t in a])
    factors=[F(1)]+H+[S[j][h] for h in q.sources for j in range(n) if h!=j]
    block={j:v for j,v in enumerate(factors)}
    extra={};levels=[dot(ak,v) for f in faces for v in f];amin=min(levels)
    for t,b in q.rho.items():
        u=F(0)
        if amin<t<1:
            points=set()
            for f in faces:
                pts=polygon_clip(f,ak,t,1)
                points.update(x for x in pts if dot(x,ak)==t)
            ring=planar_hull(points,ak);i=max(range(3),key=lambda j:abs(ak[j]))
            u=abs(3*sum(cross(v,w)[i] for v,w in zip(ring,ring[1:]+ring[:1]))/(body.volume6*ak[i]))
        block[b]=u
    for b,(l,h) in enumerate(zip(q.knots,q.knots[1:])):
        poly=clip(clip(faces,ak,h),tuple(-v for v in ak),-l)
        points=list({v for f in poly for v in f});vol=F(0);mom=F(0)
        if points:
            ref=tuple(sum(v[i] for v in points)/len(points) for i in range(3))
            for f in poly:
                for v,w in zip(f[1:-1],f[2:]):
                    wt=abs(dot(subtract(f[0],ref),cross(subtract(v,ref),subtract(w,ref))))/body.volume6
                    vol+=wt;mom+=wt*sum(dot(ak,z) for z in (ref,f[0],v,w))/4
        for e,v in enumerate(((h*vol-mom)/(h-l),(mom-l*vol)/(h-l))):block[q.vb[b,e]]=v
        for j,f in enumerate(faces):
            pts=polygon_clip(polygon_clip(f,ak,h,1),ak,l,-1)
            wt=F(0);mt=F(0)
            if len(pts)>2 and not all(dot(ak,v)==h for v in pts) or (len(pts)>2 and h==1):
                for v,w in zip(pts[1:-1],pts[2:]):
                    mass=3*abs(dot(pts[0],cross(v,w)))/body.volume6;wt+=mass
                    mt+=mass*(dot(ak,pts[0])+dot(ak,v)+dot(ak,w))/3
            for e,v in enumerate(((h*wt-mt)/(h-l),(mt-l*wt)/(h-l))):
                col=q.fv.get((j,b,e))
                if col is None:assert v==0;continue
                extra[col]=v
                for i in range(n):extra[q.fg[j,b,e,i]]=v*X[i][j]
    arr=[F(0)]*q.width
    for b,v in block.items():
        for h,(i,j) in enumerate(q.pair):arr[b*q.d+h]=v*X[i][j]
    for i,v in extra.items():arr[i]=v
    den=lcm(*(t.denominator for t in arr));vv=[int(t*den) for t in arr]
    assert all(abs(v)<=h*den for v,h in zip(vv,q.column_bounds,strict=True))
    assert all(sum(c*block[b] for c,b in grp)>=0 for grp in q.psd)
    M=q.matrix
    for j,lo in enumerate(q.lo):
        v=sum(int(M.data[h])*vv[M.indices[h]] for h in range(M.indptr[j],M.indptr[j+1]))
        assert v>=den*lo and (q.hi[j] is None or v==q.hi[j]*den),(j,q.hi[j])
    print("verified exact slice areas, volume moments and face moments;",len(q.lo),"rows;",len(q.psd),"PSD factors",flush=True)


def control(knots):
    from box_centroid import root
    from geometry import reshetov,dot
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
    d=-dot(a[0],a[s])/dot(a[0],a[0])
    for k in (0,s):
        q=Slabs(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]],k,knots,1/d if k==0 else F(1,3))
        values(q,body,order)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--tree",type=int,default=109)
    ap.add_argument("--anchor",type=int,default=8);ap.add_argument("--part",default="")
    ap.add_argument("--seconds",type=int,default=35);ap.add_argument("--probes",type=int,default=8)
    ap.add_argument("--axis",type=int,default=0);ap.add_argument("--coarse",action="store_true")
    ap.add_argument("--control",action="store_true");o=ap.parse_args()
    knots=list(map(F,[-3,-1,0,1] if o.coarse else [-3,-2,-1,F(-1,3),0,F(1,2),1]))
    if o.control:control(knots);raise SystemExit
    n=o.size;s=o.anchor;k=o.axis;p=parents(trees(n)[o.tree]);g=GroupBounds(Enclosure(n),p,s);cells=g.open
    if not cells:print("angularly impossible");raise SystemExit
    for bit in o.part:cells=g.halves(cells)[int(bit)]
    rows=g.rows(cells,o.probes)
    safe=F(10**6,max(-g.par[b][0][0] for b in cells)) if k==0 else F(1,3)
    q=Slabs(p,sorted(set([0,s,k])),[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+rows,k,knots,safe)
    st,cert=solve(q,n,o.seconds,"scs")
    print("tree",o.tree,"mark",s,"axis",k,"part",o.part,"boxes",len(cells),"status",st,"certified",bool(cert),flush=True)
    if cert:
        from check_strong import root,verify
        print("replayed integer gap",verify(q,cert,n),flush=True)
        loc=root/".desk"/"global"/f"slabs-{n}-{o.tree}-{s}-{o.part}-{o.probes}-{k}-{o.coarse}.json.gz"
        with gzip.open(loc,"wt",encoding="utf-8") as file:json.dump(dict(cells=cells,cert=cert),file,separators=(",",":"))
