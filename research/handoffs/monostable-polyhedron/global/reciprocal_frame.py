"""The facet normals and weighted facet centroids form reciprocal isotropic frames."""
import argparse
from fractions import Fraction as F
import gzip
from itertools import combinations, combinations_with_replacement
import json
from math import gcd,lcm
from covariance import Covariance
from joint_cones import storecone
from grouped import GroupBounds
from lens_exact import Enclosure
from trees import trees,parents
from strong_moment import solve


def merged(terms):
    out={}
    for i,c in terms:
        if i is not None:out[i]=out.get(i,0)+c
    return [(i,c) for i,c in out.items() if c]


class Frame(Covariance):
    def __init__(self,parent,src,rays,extra,level=1):
        super().__init__(parent,src,rays,extra)
        n=self.n;d=self.d;one=self.at[0,0];H=[i*d+one for i in self.H]
        S=self.allS;Y=self.Y;self.limits={one:(1,1)}
        lim=self.limits
        for i,k in self.pair:
            x=self.at[i,k]
            if x!=one:lim[x]=(0,1) if i==k else (-1,1)
            lim[Y+x]=(F(1,15) if i==k else F(-1,3),F(3,5))
        for h in H:lim[h]=(0,F(3,4))
        for k in S.values():
            if k is not None:lim[k]=(0,F(10,9))
        for r in self.comparisons:
            if len(r)==2 and r[0][0]==one and r[1][0] in lim:
                (_,c),(k,a)=r;lo,hi=lim[k];v=F(-c,a)
                lim[k]=(max(lo,v),hi) if a>0 else (lo,min(hi,v))
        def grow(lo,hi):
            v=self.width;self.width+=1;lim[v]=(F(lo),F(hi))
            self.column_bounds.append(int(max(abs(lo),abs(hi)).__ceil__()));return v
        U=self.U={};C=self.C={};L=self.L={}
        for i,k in self.pair:
            U[i,k]=U[k,i]=grow(0 if i==k else F(-45,32),F(45,32))
            L[i,k]=L[k,i]=grow(0 if i==k else F(-45,32),F(45,32))
        for i in range(n):
            for k in range(n):C[i,k]=grow(F(-8,15),F(8,15))
        def g(i,k):
            if k<i:i,k=k,i
            if k<n:return [(Y+self.at[i,k],2)]
            if i>=n:return [(U[i-n,k-n],1)]
            return merged([(H[k-n],1),(S[k-n,i],-1)])
        def e(i,k):
            if k<i:i,k=k,i
            if k<n:return [(self.at[i,k],1)]
            if i>=n:return [(L[i-n,k-n],5)]
            return [(C[k-n,i],5)]
        def direct(terms,eq=False):
            row=merged(terms)
            if not row:return
            de=lcm(*(F(c).denominator for _,c in row))
            a={k:int(c*de) for k,c in row};h=gcd(*a.values())
            self.add({k:v//h for k,v in a.items()},0,0 if eq else None)
        allv=list(range(2*n))
        storecone(self,allv,g);storecone(self,allv,e)
        storecone(self,allv,lambda i,k:merged([(v,5*c) for v,c in g(i,k)]+[(v,-c) for v,c in e(i,k)]))
        def budget(i,k):
            if i==-1:return [(one,15)] if k==-1 else [(H[k],5)]
            return merged(([(H[i],5)] if i==k else [])+[(U[i,k],-2)])
        storecone(self,[-1,*range(n)],budget)
        for k in allv:
            for f in (g,e):direct([pair for i in range(n,2*n) for pair in f(i,k)],True)
        # Exact projection operators sum b_j u_j^T = sum u_j b_j^T = I.
        # These identities hold even after testing the columns in the second metric.
        self.products={};baseblocks={j* d:j for j in range(1,len(self.labels))}
        def prod(a,b):
            if a==one:return b
            if b==one:return a
            k=tuple(sorted((a,b)))
            if k in self.products:return self.products[k]
            x,h=k
            if x<d and h in baseblocks:
                v=h+x;self.products[k]=v;return v
            la,ha=lim[a];lb,hb=lim[b];p=[la*lb,la*hb,ha*lb,ha*hb]
            v=grow(min(p),max(p));self.products[k]=v
            for av,bv,sg in ((la,lb,1),(ha,hb,1),(la,hb,-1),(ha,lb,-1)):
                direct([(v,sg),(a,-sg*bv),(b,-sg*av),(one,sg*av*bv)])
            return v
        def mul(x,y,sign=1):return [(prod(i,j),sign*c*h) for i,c in x for j,h in y]
        def compose(f,h,i,k,swap=0):
            return [term for j in range(n) for term in mul(f(i,j+swap*n),h(k,j+(1-swap)*n))]
        axes=sorted({*src,*(n+i for i in src)})
        for i in (allv if level>=2 else axes):
            for k in allv:
                for f,h,target in ((g,g,g),(g,e,e),(e,g,e)):
                    for swap in (0,1):
                        direct(compose(f,h,i,k,swap)+[(v,-c) for v,c in target(i,k)],True)
            for block in (range(n),range(n,2*n)):
                cols=sorted({one,*(v for j in block for f in (g,e) for v,c in f(i,j))})
                storecone(self,cols,lambda a,b:[(prod(a,b),1)])
        def contraction(i,k):
            return merged([(v,5*c) for v,c in e(i,k)]+[(v,-c) for v,c in compose(e,e,i,k)])
        storecone(self,axes,lambda i,k:merged(compose(e,e,i,k)))
        storecone(self,axes,contraction)
        # All actual spatial Gram matrices also have positive semidefinite
        # traceless-symmetric square matrices. Include joint b and u vectors.
        for f in (g,e):
            for block in ([axes] if level==0 else [sorted(set(axes+[j,n+j])) for j in range(n)]):
                def traceless(a,b):
                    i,j=a;k,l=b
                    return merged(mul(f(i,k),f(j,l),3)+mul(f(i,l),f(j,k),3)+mul(f(i,j),f(k,l),-2))
                storecone(self,list(combinations_with_replacement(block,2)),traceless)
        self.array()

    def frame_values(self,H,S,X,Y):
        from itertools import permutations
        n=self.n
        def det(a):
            return sum((-1)**sum(p[i]>p[k] for i,k in combinations(range(3),2))*
                       a[0][p[0]]*a[1][p[1]]*a[2][p[2]] for p in permutations(range(3)))
        for ids in combinations(range(n),3):
            a=[[Y[self.at[i,k]] for k in ids] for i in ids];dv=det(a)
            if dv:break
        else:raise ValueError("span has dimension below three")
        def coords(vals):
            return [det([[vals[i] if j==k else a[i][j] for j in range(3)] for i in range(3)])/dv for k in range(3)]
        b=[coords([Y[self.at[j,i]] for j in ids]) for i in range(n)]
        u=[coords([H[i]-S[i][j] for j in ids]) for i in range(n)]
        xx=[[X[i][j] for j in ids] for i in ids]
        def inner(v,m,w):return sum(v[i]*m[i][j]*w[j] for i in range(3) for j in range(3))
        out={}
        for i in range(n):
            for k in range(n):
                out[self.U[i,k]]=inner(u[i],a,u[k])/2
                out[self.L[i,k]]=inner(u[i],xx,u[k])/20
                out[self.C[i,k]]=inner(u[i],xx,b[k])/10
        return out


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("--control",action="store_true")
    ap.add_argument("--tree",type=int,default=109);ap.add_argument("--anchor",type=int,default=8)
    ap.add_argument("--size",type=int,default=10);ap.add_argument("--level",type=int,default=1)
    ap.add_argument("--part",default="");ap.add_argument("--probes",type=int,default=8)
    ap.add_argument("--seconds",type=int,default=60);o=ap.parse_args()
    if o.control:
        import covariance,check_strong
        class Control(Frame):
            def __init__(self,*args):super().__init__(*args,level=o.level)
        covariance.Covariance=Control
        print("verified exact reciprocal-frame model",check_strong.control(cov=True),flush=True);raise SystemExit
    n=o.size;s=o.anchor;p=parents(trees(n)[o.tree]);bounds=GroupBounds(Enclosure(n),p,s);ids=bounds.open
    for bit in o.part:ids=bounds.halves(ids)[int(bit)]
    q=Frame(p,[0,s],[([-1]+[0]*(n-1),s)],[[(-1,0,0),(-3,0,s)]]+bounds.rows(ids,o.probes),o.level)
    st,cert=solve(q,n,o.seconds,"scs")
    print("tree",o.tree,"mark",s,"group",o.part,"status",st,"certified",bool(cert),flush=True)
    if cert:
        from check_strong import verify,root
        print("independent integer gap",verify(q,cert,n),flush=True)
        path=root/".desk"/"global"/f"reciprocal-{n}-{o.tree}-{s}-{o.probes}-{o.part}-{o.level}.json.gz"
        with gzip.open(path,"wt",encoding="utf-8") as f:json.dump(dict(cells=ids,cert=cert),f)
