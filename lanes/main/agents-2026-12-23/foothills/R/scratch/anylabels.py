"""The normal term of any hydra X, labels from any well-order; here numbers, and w+n written as 100+n (uses labels.py with a longer list LB).
v(j,X): the normal contents that a point of label j has instead of X; read from the left. term(X): the normal sum with the rank of X, any labels at the ground.
usage: anylabels.py SIZE N LABELS...   hydras X with fewer than SIZE points, calls with fewer than N copies, e.g. 5 7 0,1,2,3 0,1,100"""
import sys, bisect
from functools import lru_cache
import labels as L
SZ,N=int(sys.argv[1]),int(sys.argv[2])
L.LB[:]=[0,1,2,3,100,101]; L.PICK[:]=[0,1,2,3,4,5,6,7,100,101,102,103]
def add(V,e): return tuple(c for c in V if c>=e)+(e,)
@lru_cache(None)
def occ(X): return frozenset(k for k,_ in X)|frozenset(l for _,Z in X for l in occ(Z))
def comb(V,m,e):
    A=add(V,e)
    if m<A: return A
    return m if all(c>=e for c in m) else add(m,e)
@lru_cache(None)
def v(j,X):
    if not X: return ()
    k,Z=X[-1]; V=v(j,X[:-1]); e=(k,v(k,Z))
    if k<j: return add(V,e)
    m=v(j,Z); r=comb(V,m,e)
    for q in sorted({l+1 for l in occ(X)|{j} if j<l+1<k},reverse=True):
        z=v(q,X)
        if z==r: break
        r=comb(V,m,(q,z))
    return r
@lru_cache(None)
def term(X):
    if not X: return ()
    k,Z=X[-1]
    return comb(term(X[:-1]),term(Z),(0,v(0,X if k else Z)))
def calls(t,n):
    C,S,l=L.path(t)
    if l==0: yield from L.calls(t,n); return
    for i in L.PICK:
        if i<l:
            a=0
            while a<len(C) and C[a][1]>i: a+=1
            X=S
            for _ in range(n): X=S+((i,L.plug(C[:a],X)),)
            yield L.plug(C,X)
@lru_cache(None)
def allr(n,lb):
    if n==0: return [()]
    return [r+((k,X),) for s in range(1,n+1) for k in lb for X in allr(s-1,lb) for r in allr(n-s,lb)]
def run(lb):
    al=sorted({X for s in range(SZ) for X in L.rows(s) if all(k==0 for k,_ in X)}|{((0,X),) for s in range(SZ) for X in L.rows(s) if L.ok((0,X))})
    c=dict(h=0,notnormal=0,notself=0,notdown=0,left=0); ex={}
    c['notself']=sum(term(t)!=t for t in al)
    for s in range(1,SZ):
        for X in allr(s,lb):
            t=X; T=term(t); c['h']+=1
            if not L.normal(T) or any(k for k,_ in T): c['notnormal']+=1; ex.setdefault('notnormal',(t,T))
            R=[(r,term(r)) for n in range(N) for r in calls(t,n)]
            b=[(r,q) for r,q in R if not q<T]
            if b: c['notdown']+=1; ex.setdefault('notdown',(t,T,b[0]))
            i=bisect.bisect_left(al,T)
            if i and not any(al[i-1]<=q for _,q in R): c['left']+=1; ex.setdefault('left',(t,T,al[i-1],max(q for _,q in R)))
    print(lb,len(al),c); [print(' ',k,x) for k,x in ex.items()]
if __name__=='__main__':
    for g in sys.argv[3:]: run(tuple(map(int,g.split(','))))
