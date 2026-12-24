"""lav.py: rows on critical names, by the finite Laver table A_N: act(a,k) = v2(a * 2^k), crit(a) = v2(a). As `check` in RealizeRowSolver, cutoff N = largest entry + 1."""
import sys, itertools, functools
from array import array
@functools.lru_cache(None)
def table(N):
    M=2**N;R=[None]*(M+1);R[M]=list(range(M+1))
    for a in range(M-1,0,-1):
        r=[0]*(M+1);x=a+1;b=1;per=[]
        while True:
            per.append(x)
            if x==M: break
            x=R[x][a+1]
        p=len(per)
        for b in range(1,M+1): r[b]=per[(b-1)%p]
        R[a]=r
    return R
def v2(x): return (x&-x).bit_length()-1
@functools.lru_cache(None)
def acts(N):
    R=table(N);return [(v2(a),tuple(v2(R[a][2**k]) for k in range(N+1))) for a in range(1,2**N+1)]
@functools.lru_cache(None)
def row(xs,l):
    N=max(xs)+1
    for c,f in acts(N):
        if c==xs[0] and all(f[xs[i]]==xs[i+l] for i in range(len(xs)-l)): return True
    return False
def steps(n): return [(n-1)//2] if n%2 else [1] if n==4 else [n//2,n//2-1]
def rows(i):
    "the rows number i (last entries i, i+1; at least three entries), with their steps"
    for k in range(1,i+1):
        for s in itertools.combinations(range(i),k):
            t=s+(i,i+1)
            for l in steps(len(t)): yield t,l
def good(x,i): return [(t,l) for t,l in rows(i) if row(tuple(x[j] for j in t),l)]
if __name__=='__main__':
    B=int(sys.argv[1]) if len(sys.argv)>1 else 9
    print('triples without a word (entries <7):',[t for t in itertools.combinations(range(7),3) if not row(t,1)])
    q=[x for x in itertools.combinations(range(B),4) if row(x[:3],1) and row(x,1)]
    print('charts of the base',len(q),q[:40])
    # sets of 5 points
    P={}
    for x in itertools.combinations(range(B),5):
        if row(x[:3],1) and row(x[:4],1):
            g=good(x,3)
            if g: P[x]=frozenset(g)
    print('5-point charts',len(P));
    for x in list(P)[:30]: print(x,sorted(P[x]))
