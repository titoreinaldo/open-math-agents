"""Branch-certified ray contacts and affine centroid bounds on incident polygons."""

from fractions import Fraction as F
import argparse
from itertools import combinations
import json
from pathlib import Path
import time

from conic import np
from moment_lp import Lift
from trees import trees,parents


class FaceRays(Lift):
    def __init__(self,parent,sources=(0,),rays=(),extra=(),cap=(10,9)):
        n=len(parent)
        e=np.eye(n,dtype=int)
        # Necessary signs for a nonzero direction are retained at every lift.
        rayrows=list(extra)
        for coeff,j in rays:
            for k in range(n):
                if k==j:continue
                rayrows.append([(int(c),i,j) for i,c in enumerate(coeff) if c]+[
                               (-int(c),i,k) for i,c in enumerate(coeff) if c])
            # -K/3 is contained in K.
            for k in range(n):
                rayrows.append([(3*int(c),i,j) for i,c in enumerate(coeff) if c]+[
                               (int(c),i,k) for i,c in enumerate(coeff) if c])
        super().__init__(parent,sources,rayrows,cap)
        # The normalization also works when w=0. In that case all ray rows
        # are zero, so the disjunction admits the true shape at this node.
        for coeff,j in rays:
            h=self.H[j]
            for k,blocks in self.S.items():
                sj=blocks[j]
                for one in (True,False):
                    items=[]
                    for i,c in enumerate(coeff):
                        if not c:continue
                        ij=self.at[i,j];ik=self.at[i,k]
                        if one:items.extend([(3*c,sj,ij),(-c,h,ij),(c,h,ik)])
                        else:items.extend([(-3*c,sj,ij),(9*c,h,ij),(-c,h,ik)])
                    self.terms(items)
        self.array()


def exact_shape_control():
    """Evaluate every base row and extra ray inequality on an exact 14-facet witness."""
    import sys
    root=Path(__file__).resolve().parents[1]
    sys.path.insert(0,str(root))
    from geometry import dot,cross,subtract
    from geometry import reshetov,planar_hull
    body=reshetov()
    st=body.statuses()
    r=st.index('stable');perm=[r]+[i for i in range(len(st)) if i!=r]
    facet=[body.facets[i] for i in perm];a=[body.polar[i] for i in perm]
    n=len(a)
    x=[[dot(z,v)/dot(a[0],a[0]) for v in a] for z in a]
    parent=tuple([-1]+[max(range(n),key=lambda j:x[i][j]) for i in range(1,n)])
    H=[];S=[]
    for j in range(n):
        face=[subtract(pt,body.centroid) for pt in planar_hull(facet[j],a[j])]
        m=F(0);sx=[F(0)]*n;b=face[0]
        for c,d in zip(face[1:-1],face[2:]):
            w=abs(dot(b,cross(c,d)))/body.volume6
            m+=3*w
            for i in range(n):sx[i]+=w*(3-dot(a[i],b)-dot(a[i],c)-dot(a[i],d))
        H.append(m);S.append(sx)
    coeff=[0]*n;coeff[0]=-2;coeff[4]=1;coeff[9]=3
    j=max(range(n),key=lambda j:sum(c*x[i][j] for i,c in enumerate(coeff)))
    p=FaceRays(parent,sources=(0,4),rays=[(coeff,j)])
    # Normalize all moments to one common integer denominator before sparse products.
    from math import lcm
    factors=[F(1)]+H+[S[j][k] for k in p.sources for j in range(n) if k!=j]
    xx=[x[i][j] for i,j in p.pair]
    den1=lcm(*(q.denominator for q in factors));den2=lcm(*(q.denominator for q in xx))
    vec=[int(z*den1)*int(v*den2) for z in factors for v in xx]
    norm=den1*den2
    for i,lo in enumerate(p.lo):
        a,b=p.matrix.indptr[i:i+2]
        row=sum(int(c)*vec[int(j)] for j,c in zip(p.matrix.indices[a:b],p.matrix.data[a:b]))
        assert row>=lo*norm and (p.hi[i] is None or row<=p.hi[i]*norm),(i,row)
    return len(p.lo)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--control",action="store_true")
    ap.add_argument("--size",type=int,default=10)
    ap.add_argument("--index",type=int,default=718)
    ap.add_argument("--minroot",type=int,default=9)
    ap.add_argument("--sources",type=int,nargs="+",default=[0])
    ap.add_argument("--ray",type=int,nargs=3,metavar=("I","J","P"))
    ap.add_argument("--rounds",type=int,default=2)
    a=ap.parse_args()
    if a.control:print("exact physical control rows",exact_shape_control(),flush=True)
    else:
        n=a.size;p=parents(trees(n)[a.index])
        w=np.zeros(n,dtype=int);w[0]=-1
        rays=[(w.tolist(),a.minroot)]
        if a.ray:
            i,j,win=a.ray;v=np.zeros(n,dtype=int);v[i]=1;v[j]-=1
            rays.append((v.tolist(),win))
        extra=[[(-1,0,0),(-3,0,a.minroot)]]
        t=time.monotonic();q=FaceRays(p,sources=a.sources,rays=rays,extra=extra)
        print("rows",len(q.lo),"variables",q.width,flush=True)
        s,cert,iteration=q.run(a.rounds)
        print(s,iteration,"seconds",round(time.monotonic()-t,1),flush=True)
        if s=="exact":
            loc=Path(__file__).resolve().parents[1]/".desk"/"global"/f"ray-{a.size}-{a.index}-{a.minroot}-{a.ray}-{a.sources}.json"
            loc.write_text(json.dumps(cert))

