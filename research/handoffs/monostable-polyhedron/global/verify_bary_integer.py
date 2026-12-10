"""Small standard-library replayer for the opposite-root interpolation certificates."""

from fractions import Fraction as F
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parent))
from trees import origin_mixtures,parents,trees,trimmed


def dimension_forms(p,x,t):
    # x contains the scalar coordinates of the nonroot normals.
    x=[0,*x];d=[0]
    for j in p[1:]:d.append(d[j]+1)
    mu=2*x[t[0]]+2*x[t[1]]+x[t[2]]
    ans=[sum(10*x[i]**2+6*x[i]*mu for i in range(1,len(p)) if p[i]==0)]
    for i,j in enumerate(p[1:],1):
        if j==0:continue
        ans.append(2*x[i]*(x[i]-x[j]))
        ans.append(x[i]**2-x[j]**2)
        for k in range(1,len(p)):
            if d[k]<d[i]-1:ans.append(2*x[i]*(x[k]-x[i]))
            elif d[k]==d[i]-1 and k!=j:ans.append(2*x[i]*(x[k]-x[j]))
    return ans


def verify_matrix(p,t,z):
    n=len(p)-1
    assert z and z[0][0]==0 and all(type(i) is int and type(w) is int and w>0 for i,w in z)
    assert len({i for i,w in z})==len(z)
    def quadratic(active):
        v=[int(i in active) for i in range(n)]
        ans=dimension_forms(p,v,t)
        assert all(0<=i<len(ans) for i,w in z)
        return sum(w*ans[i] for i,w in z)
    diag=[quadratic([i]) for i in range(n)]
    A=[[F(v if i==j else 0) for i in range(n)] for j,v in enumerate(diag)]
    for i,j in combinations(range(n),2):
        A[i][j]=A[j][i]=F(quadratic((i,j))-diag[i]-diag[j],2)
    for k in range(n):
        diagk=A[k][k]
        assert diagk>0
        for i in range(k+1,n):
            for j in range(i,n):
                A[i][j]=A[j][i]=A[i][j]-A[i][k]*A[j][k]/diagk


def run(path):
    t0=time.monotonic();z=json.loads(gzip.decompress(path.read_bytes()))
    n=z["size"];tab=trees(n)
    assert len(z["excluded"])==len(set(z["excluded"])) and all(0<=q<len(tab) for q in z["excluded"])
    keys=set()
    for p,t,weights in z["table"]:
        key=(tuple(p),tuple(t))
        assert key not in keys
        verify_matrix(*key,weights)
        keys.add(key)
    needed=set();uses=0
    for i in z["excluded"]:
        p=parents(tab[i]);root_children=tuple(j for j,k in enumerate(p) if k==0)
        for t in origin_mixtures(n):
            new,m,_=trimmed(p,t,root_children)
            needed.add((new,(*sorted(m[:2]),m[2])));uses+=1
    assert needed==keys
    print("verified tree types",len(z["excluded"]),"mixture cases",uses,"distinct matrices",len(keys),
          "seconds",round(time.monotonic()-t0,1),flush=True)


if __name__=="__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/".desk"/"global"/"bary10-integers.json.gz")

