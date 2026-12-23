# Names below eps_0 with their least number of rows, listed one by one (no recursion on the numbers).
# A term is the tuple of its exponents, decreasing: sum of w^e. Definitions: rowsT, sT_rows, pTape_rows (RoadCrossRootOpsRows, OpsCoef).
import sys,functools
from collections import Counter
@functools.lru_cache(None)
def cmp(a,b):
    for x,y in zip(a,b):
        c=cmp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def add(a,b): return tuple(x for x in a if not b or cmp(x,b[0])>=0)+b
def tt(m): return () if m==0 else (tt(m-1),)
@functools.lru_cache(None)
def L(e):                      # rows of the block of rank w^(w^e): e = tt m + s with the greatest m
    m=0
    while cmp(tt(m+1),e)<=0: m+=1
    s=e[1:] if m and cmp(e[0],tt(m-1))==0 else e
    assert add(tt(m),s)==e and cmp(s,tt(m+1))<0
    return m+1+P(s)
@functools.lru_cache(None)
def P(t): return sum(L(e) for e in t)        # rows of the block of rank w^t
def N(u): return 2+sum(1+P(e) for e in u)
def sums(E,w,K):               # all decreasing sequences of members of E with weight at most K
    E=sorted(E,key=functools.cmp_to_key(cmp),reverse=True); out=[]
    def go(i,left,cur):
        out.append(tuple(cur))
        for j in range(i,len(E)):
            if w(E[j])<=left: go(j,left-w(E[j]),cur+[E[j]])
    go(0,K,[]); return out
K=int(sys.argv[1]); n=K-2      # up to K rows
E={()}
while True:                    # exponents e with L(e) <= n: every part of e has smaller L or is a tower
    T=E|{tt(m) for m in range(n+1)}
    F={e for p in sums({x for x in T if L(x)<=n},L,n) for e in [p]+[add(tt(m),p) for m in range(n+1)] if L(e)<=n}|E
    if F==E: break
    E=F
A=[t for t in sums(E,L,n)]
U=sums(A,lambda e:1+P(e),n)
assert len(set(U))==len(U)
C=Counter(N(u) for u in U); print('exponents',len(E),'names',len(U)); print([C[k] for k in range(2,K+1)])
F=[u for u in U if all(all(x==() for x in e) for e in u)]   # below w^w: exponents finite
D=Counter(N(u) for u in F); print('below w^w',[D[k] for k in range(2,K+1)])
