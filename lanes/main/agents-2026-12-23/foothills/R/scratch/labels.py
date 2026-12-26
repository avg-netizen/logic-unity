"""Hydras with labels, here 0,1,2,3 and w, w+1 written as 100, 101, against Buchholz's normal terms. A hydra is a row (tuple) of (label, row).
Order: rows lexicographically, label first, then contents. Normal: rows fall, and for each D_k a: G_k a < a (contents of points with labels >= k reached
through such points). Call: last leaf of label v > 0: any smaller label i, down to the first point with label <= i; label 0: copies of the point.
Test, for each normal term t with ground label 0 from a list: every result is normal and smaller; the next smaller term of the list is passed.
usage: labels.py SIZE N"""
import sys
from functools import lru_cache
SZ,N=int(sys.argv[1]),int(sys.argv[2])
LB=[0,1,2,100,101]; PICK=[0,1,2,3,100,101]
@lru_cache(None)
def G(k,r):
    s=set()
    for i,X in r:
        if i>=k: s.add(X); s|=G(k,X)
    return frozenset(s)
@lru_cache(None)
def ok(c): return normal(c[1]) and all(y<c[1] for y in G(c[0],c[1]))
@lru_cache(None)
def normal(r): return all(a>=b for a,b in zip(r,r[1:])) and all(map(ok,r))
@lru_cache(None)
def pts(s): return [(k,X) for k in LB for X in rows(s-1) if ok((k,X))]
@lru_cache(None)
def rows(n):
    if n==0: return [()]
    return [(c,)+r for s in range(1,n+1) for c in pts(s) for r in rows(n-s) if not r or r[0]<=c]
def path(t):
    C=[]
    while t[-1][1]: C.append((t[:-1],t[-1][0])); t=t[-1][1]
    return C[::-1],t[:-1],t[-1][0]
def plug(C,X):
    for P,k in C: X=P+((k,X),)
    return X
def calls(t,n):
    C,S,v=path(t)
    if v==0:
        if not C: return [S]
        P,j=C[0]; return [plug(C[1:],P+((j,S),)*(n+1))]
    out=[]
    for i in PICK:
        if i<v:
            a=0
            while C[a][1]>i: a+=1
            X=S
            for _ in range(n): X=S+((i,plug(C[:a],X)),)
            out.append(plug(C,X))
    return out
if __name__=='__main__':
    al=sorted({((0,X),) for s in range(SZ) for X in rows(s) if ok((0,X))})
    bad=nn=left=0; prev=None
    for t in al:
        R=[r for n in range(N) for r in calls(t,n)]
        bad+=sum(not r<t for r in R); nn+=sum(not normal(r) for r in R)
        if prev is not None and not any(prev<=r for r in R): left+=1
        prev=t
    print('terms',len(al),'not down',bad,'not normal',nn,'left out',left)
