"""Facet centroids and opposite support vertices as unweighted isotropic points."""
import argparse
from fractions import Fraction as F
import gzip
from itertools import combinations
import json
from math import gcd,lcm
from covariance import Covariance
from grouped import GroupBounds
from joint_cones import storecone
from lens_exact import Enclosure
from reciprocal_frame import merged
from strong_moment import solve
from trees import trees,parents


class PrimalContacts(Covariance):
    def __init__(self,parent,src,rays,extra,owners=(),level=1):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;one=self.at[0,0];H=[i*d+one for i in self.H]
        S=self.allS;Y=self.Y;s=src[-1];self.anchor=s;self.products={}
        pcount=2*n+2;foot=2*n;opp=foot+1;lim={one:(1,1)}
        for j,k in self.pair:
            x=self.at[j,k]
            if x!=one:lim[x]=(0,1) if j==k else (-1,1)
            lim[Y+x]=(F(1,15) if j==k else F(-1,3),F(3,5))
        for v in H:lim[v]=(0,F(3,4))
        for v in S.values():
            if v is not None:lim[v]=(0,F(10,9))
        for row in self.comparisons:
            if len(row)==2 and row[0][0]==one and row[1][0] in lim:
                (_,c),(k,a)=row;lo,hi=lim[k];v=F(-c,a)
                lim[k]=(max(lo,v),hi) if a>0 else (lo,min(hi,v))
        def grow(lo,hi):
            v=self.width;self.width+=1;lim[v]=(F(lo),F(hi))
            self.column_bounds.append(int(max(abs(lo),abs(hi)).__ceil__()));return v
        def put(terms,eq=False):
            terms=merged(terms)
            if not terms:return
            den=lcm(*(F(c).denominator for _,c in terms));vals={k:int(c*den) for k,c in terms}
            g=gcd(*vals.values());self.add({i:c//g for i,c in vals.items()},0,0 if eq else None)
        def bound(k,lo,hi):
            if k is None:return
            put([(k,1),(one,-lo)]);put([(k,-1),(one,hi)])
        def prod(a,b):
            if a is None or b is None:return None
            if a==one:return b
            if b==one:return a
            k=tuple(sorted((a,b)))
            if k in self.products:return self.products[k]
            la,ha=lim[a];lb,hb=lim[b]
            vv=[la*lb,la*hb,ha*lb,ha*hb];z=self.products[k]=grow(min(vv),max(vv))
            for x,y,sg in ((la,lb,1),(ha,hb,1),(la,hb,-1),(ha,lb,-1)):
                put([(z,sg),(a,-sg*y),(b,-sg*x),(one,sg*x*y)])
            return z
        ss=self.ss={};G=self.G={};dx=self.at[0,s]
        for j in range(pcount):
            for i in range(n):
                if (j==i or (j==foot and i==0) or (j==opp and i==s)
                    or (j==n and i in owners)):ss[j,i]=None;continue
                l,h=0,4
                if j==n+i:l=F(4,3)
                if j==foot:
                    a,b=lim[self.at[0,i]];l,h=1-b,1-a
                if j==opp:
                    amin,amax=lim[dx];vmin,vmax=lim[self.at[0,i]]
                    if amax<0:
                        v=[1-F(u)/v for u in (vmin,vmax) for v in (amin,amax)];l,h=max(l,min(v)),min(h,max(v))
                z=ss[j,i]=grow(l,h);bound(z,l,h)
        for j in range(pcount):
            for k in range(j,pcount):
                v=G[j,k]=G[k,j]=grow(0 if j==k else F(-15,16),F(15,16))
                bound(v,*lim[v])
        # Every slack lies below its own global maximum.
        for j in range(pcount):
            for i in range(n):put([(ss[n+i,i],1),(ss[j,i],-1)])
        for i in range(n):
            put([(ss[foot,i],1),(self.at[0,i],1),(one,-1)],True)
            put([(dx,1),(prod(dx,ss[opp,i]),-1),(self.at[0,i],-1)],True)
        for j in range(pcount):put([(prod(dx,G[opp,j]),1),(G[foot,j],-1)],True)
        for j in range(n):
            for k in range(n):put([(prod(H[j],ss[j,k]),1),(S[j,k],-1)],True)
        # Exact boundary balances tested at each point, including vertices.
        for j in range(pcount):
            put([(prod(H[t],ss[j,t]),1) for t in range(n)]+[(one,-3)],True)
            for k in range(n):
                put([(prod(S[t,k],ss[j,t]),1) for t in range(n)]+[(ss[j,k],1),(one,-4)],True)
        def form(i,j):
            if j<i:i,j=j,i
            if j<n:return [(Y+self.at[i,j],4)]
            if i>=n:return [(G[i-n,j-n],4)]
            return merged([(one,1),(ss[j-n,i],-1)])
        storecone(self,list(range(n+pcount)),form)
        # The sharp two-sided variance bound implies the stated inequalities
        # on the lengths of lambda p - mu q in volume-isotropic coordinates.
        for p,q in combinations(range(pcount),2):
            for a,b in ((1,1),(1,2),(2,1),(1,3),(3,1)):
                put([(G[p,p],-16*a*a),(G[q,q],-16*b*b),(G[p,q],32*a*b),
                     (one,15*(a*a+b*b)+10*a*b)])
        incident=[(0,foot),(s,opp)]+[(k,n) for k in owners]
        for j,p in incident:
            for i in range(n):
                put([(ss[j,i],3),(ss[p,i],-1)])
                put([(ss[j,i],-3),(ss[p,i],1),(ss[n+i,i],2)])
            # (3 c_j - p)/2 is in the convex polygon F_j.
            put([(G[j,j],-36),(G[p,p],-4),(G[j,p],24),(one,15)])
            def face(i,k):
                if i<0 and k<0:return [] if i!=k else [(H[j],1 if i==-2 else 8)]
                if i==-2:return merged([(H[j],1),(S[j,k],-1)])
                if i==-1:return merged([(S[j,k],1),(prod(H[j],ss[p,k]),-1)])
                return [(self.TT[j]+self.at[i,k],1)]
            storecone(self,[-2,-1,*range(n)],face)
        if level:
            # Since sum H_j c_j=0 and sum H_j a_j c_j^T=I, the
            # tetrahedral decomposition about p transports its first moment.
            for k in range(pcount):
                put([(prod(H[t],G[t,k]),1) for t in range(n)],True)
            for p in ([foot,opp,n,n+s] if level==1 else range(pcount)):
                for k in range(pcount):
                    put([(prod(prod(H[t],ss[p,t]),G[t,k]),1) for t in range(n)]+[(G[p,k],1)],True)
        self.array()

    def frame_values(self,H,S,X,Y):
        from check_strong import reshetov,dot,subtract
        from itertools import permutations
        body=reshetov();a0=body.polar;rt=body.statuses().index("stable")
        order=[rt];prev=[rt]
        while len(order)<len(a0):
            nxt=[i for i in range(len(a0)) if i not in order and max(dot(a0[i],a0[j]) for j in prev)>dot(a0[i],a0[i])]
            assert nxt;order+=nxt;prev=nxt
        a=[a0[j] for j in order];n=len(a);s=self.anchor
        pts=sorted(subtract(v,body.centroid) for v in body.vertices)
        raw=[[1-S[j][i]/H[j] for i in range(n)] for j in range(n)]
        for t in range(n):
            p=min(pts,key=lambda v:dot(a[t],v));raw.append([dot(b,p) for b in a])
        raw.extend([list(X[0]),[v/X[0][s] for v in X[0]]])
        def det(mat):
            return sum((-1)**sum(p[i]>p[k] for i,k in combinations(range(3),2))*
                       mat[0][p[0]]*mat[1][p[1]]*mat[2][p[2]] for p in permutations(range(3)))
        for ids in combinations(range(n),3):
            M=[[Y[self.at[i,k]] for k in ids] for i in ids];dd=det(M)
            if dd:break
        else:raise ValueError("normals do not span three dimensions")
        coords=[[det([[v[j] if t==k else M[h][t] for t in range(3)] for h,j in enumerate(ids)])/dd
                 for k in range(3)] for v in raw]
        out={col:1-raw[p][i] for (p,i),col in self.ss.items() if col is not None}
        assert all(raw[p][i]==1 for (p,i),col in self.ss.items() if col is None)
        out.update({col:sum(raw[p][i]*z for i,z in zip(ids,coords[q]))/16
                    for (p,q),col in self.G.items()})
        return out


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--control",action="store_true");ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--tree",type=int,default=431);ap.add_argument("--anchor",type=int,default=4)
    ap.add_argument("--part",default="");ap.add_argument("--level",type=int,default=1)
    ap.add_argument("--owners",nargs="*",type=int,default=[]);ap.add_argument("--seconds",type=int,default=40)
    ap.add_argument("--probes",type=int,default=10);o=ap.parse_args()
    if o.control:
        import covariance,check_strong
        class Control(PrimalContacts):
            def __init__(self,*args):super().__init__(*args,owners=o.owners,level=o.level)
        covariance.Covariance=Control
        print("verified exact unweighted face and extreme-point constraints",check_strong.control(cov=True),flush=True)
    else:
        n=o.size;p=parents(trees(n)[o.tree]);s=o.anchor;g=GroupBounds(Enclosure(n),p,s);ids=g.open
        for bit in o.part:ids=g.halves(ids)[int(bit)]
        q=PrimalContacts(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+g.rows(ids,o.probes),o.owners,o.level)
        st,cert=solve(q,n,o.seconds,"scs");print("tree",o.tree,"mark",s,"group",o.part,"owners",o.owners,"status",st,"certificate",bool(cert),flush=True)
        if cert:
            from check_strong import verify,root
            print("replayed integer infeasibility gap",verify(q,cert,n),flush=True)
            out=root/".desk"/"global"/f"primal-{n}-{o.tree}-{s}-{o.level}-{o.part}-{o.owners}.json.gz"
            with gzip.open(out,"wt",encoding="utf-8") as f:json.dump(dict(cells=ids,cert=cert),f)

