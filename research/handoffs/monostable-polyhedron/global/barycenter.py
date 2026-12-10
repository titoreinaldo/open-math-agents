"""Root-facet barycenter test. A fixed root-child multiplier permits interpolation."""

from functools import lru_cache
from collections import Counter

from conic import combine, np
from trees import depths, origin_mixtures, parents, trees, trimmed


def sym(i, j):
    return np.outer(i,j)+np.outer(j,i)


def matrices(parent, mixture):
    n = len(parent)-1
    mu5 = np.zeros(n, dtype=int)
    for j, value in zip(mixture, (2,2,1)):
        mu5[j-1] = value
    eye = np.eye(n, dtype=int)
    u = np.vstack([np.zeros(n, dtype=int),eye])
    # Clear the denominator 5, with a0 = -3 sum(mu_i a_i).
    root = np.zeros((n,n),dtype=int)
    out = []
    dep = depths(parent)
    for i, p in enumerate(parent[1:], 1):
        ei = u[i]
        if p == 0:
            root += 10*np.outer(ei,ei)+3*sym(ei,mu5)
        else:
            out.append(2*np.outer(ei,ei)-sym(ei,u[p]))
            out.append(np.outer(ei,ei)-np.outer(u[p],u[p]))
            for j in range(1,len(parent)):
                if dep[j] < dep[i]-1:
                    out.append(sym(ei,u[j]-ei))
                elif dep[j] == dep[i]-1 and j != p:
                    out.append(sym(ei,u[j]-u[p]))
    return [root, *out]


def exact_pd(matrix):
    """Fraction-free elimination; every leading pivot must be positive."""
    a = [[int(v) for v in row] for row in matrix]
    old = 1
    for i in range(len(a)):
        p = a[i][i]
        if p <= 0:
            return False
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                v=(p*a[j][k]-a[j][i]*a[i][k])//old
                a[j][k]=a[k][j]=v
        old=p
    return True


@lru_cache(maxsize=None)
def solve_key(parent, mixture):
    raw=matrices(parent,mixture)
    scales=np.array([max(1,np.abs(a).max()) for a in raw])
    margin, weights=combine([a/s for a,s in zip(raw, scales)])
    if margin <= 1.e-9 or weights[0] <= 0:
        return None
    ws=weights/scales
    for scale in (10**5,10**8,10**11):
        w=[max(0,round(float(x/ws.max())*scale)) for x in ws]
        if w[0] and exact_pd(sum(v*a.astype(object) for v,a in zip(w,raw) if v)):
            return tuple(w)
    return None


def test(parent, exhaustive=False):
    children=tuple(i for i,p in enumerate(parent) if p==0)
    d=depths(parent)
    mixtures=sorted(origin_mixtures(len(parent)),key=lambda t: -sum(w*d[i] for w,i in zip((2,2,1),t)))
    fail=[]
    for mix in mixtures:
        p,m,_=trimmed(parent,mix,children)
        m=(*sorted(m[:2]),m[2])
        if solve_key(p,m) is None:
            fail.append(mix)
            if not exhaustive:
                break
    return fail


if __name__ == "__main__":
    import argparse,json,time
    parser=argparse.ArgumentParser()
    parser.add_argument("--size",type=int,default=10)
    parser.add_argument("--start",type=int,default=0)
    parser.add_argument("--end",type=int)
    parser.add_argument("--log")
    args=parser.parse_args()
    tab=trees(args.size);end=min(len(tab),args.end or len(tab))
    stats=Counter(); failures=[];start=time.monotonic()
    for i in range(args.start,end):
        p=parents(tab[i]);bad=test(p)
        if bad:
            failures.append([i,p,bad[0]])
        stats["unresolved" if bad else "excluded"]+=1
        if (i-args.start+1)%25==0 or i==end-1:
            print(i,dict(stats),solve_key.cache_info().currsize,round(time.monotonic()-start,1),flush=True)
    if args.log:
        with open(args.log,"w") as f:json.dump(dict(size=args.size,totals=stats,unresolved=failures),f)
