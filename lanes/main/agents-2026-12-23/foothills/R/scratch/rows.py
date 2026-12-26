"""Points of the top kinds T, T+1, ..., T+s-1 (T = K+1) keep m_0, ..., m_{s-1} rows of contents (each m >= 1), points of kinds 0..K one row.
One row of letters, changed at the end only. Child = (k, (row,)) for k <= K, (T+t, (a_1, ..., a_m)) for the top, the rows a_i with children of kinds <= K.
Row = tuple of children, falling. Order: kind first, then the contents from the first row on, rows lexicographically: Python's order of tuples.
Normal, as Buchholz: D_k a is normal if a is and G_k a < a; G_k a: contents of all points of kind >= k reached through such points and through top points.
Rule, by the last leaf (deepest at the end):
 kind 0 in a point of kind <= K:   copies of the point
 kind 0 at the end of row i < m of a top point: goes away, and row i+1 receives what a leaf T would fetch
 kind 0 at the end of row m:       copies of the top point
 kind j, 1 <= j <= K:  down to the first point of kind < j, a point of kind j-1 with raised copies in its place
 a top point with all rows empty:  kind T: the leaf of kind T, the same with j = T; kind T+t, t > 0: a point of kind T+t-1, row 1 receives what a leaf T would fetch
usage: rows.py K m0,m1,... SIZE N [broken]     (broken: controls, row i+1 or the next lower kind receives only leaves)"""
import sys
from functools import lru_cache
K,SZ,NN=int(sys.argv[1]),int(sys.argv[3]),int(sys.argv[4]); ms=[int(x) for x in sys.argv[2].split(',')]; T=K+1; TT=T+len(ms)-1; BR=len(sys.argv)>5
E=()
Z0=(0,(E,))
def typ(r):
    """type of a row: ('0',), ('s', r'), ('l', f) or ('d', j, D): j-leaf looking for a point of kind < j; D(y): y in its place"""
    if not r: return ('0',)
    P,(k,X)=r[:-1],r[-1]
    if k<=K:
        t=typ(X[0]); pt=lambda Y:P+((k,(Y,)),)
        if t[0]=='0': return ('s',P) if k==0 else ('d',k,lambda y:P+y)
        if t[0]=='s': return ('l',lambda n:P+((k,(t[1],)),)*(n+1))
        if t[0]=='l': return ('l',lambda n:pt(t[1](n)))
        j,D=t[1],t[2]
        if j<=k: return ('d',j,lambda y:pt(D(y)))
        def f(n):                                   # found: k < j
            y=E
            for _ in range(n): y=((j-1,(D(y),)),)
            return pt(D(y))
        return ('l',f)
    m=ms[k-T]
    i=max([i for i in range(m) if X[i]],default=-1)
    leaves=lambda f:('l',lambda n:f((Z0,)*n))          # controls only
    if i<0 and k==T: return ('d',T,lambda y:P+y)
    if i<0:
        dn=lambda y:P+((k-1,(y,)+(E,)*(ms[k-1-T]-1)),)
        return leaves(dn) if BR else ('d',T,dn)
    put=lambda *c:P+((k,X[:i]+c+(E,)*(m-i-len(c))),)
    t=typ(X[i])
    if t[0]=='s':
        if i==m-1: return ('l',lambda n:put(t[1])+(put(t[1])[-1],)*n)
        return leaves(lambda y:put(t[1],y)) if BR else ('d',T,lambda y:put(t[1],y))
    if t[0]=='l': return ('l',lambda n:put(t[1](n)))
    return ('d',t[1],lambda y:put(t[2](y)))
@lru_cache(None)
def G(k,r):
    s=set()
    for kk,X in r:
        if kk>=T:
            for a in X: s|=G(k,a)
        elif kk>=k: s.add(X[0]); s|=G(k,X[0])
    return frozenset(s)
@lru_cache(None)
def normal(r):
    for a,b in zip(r,r[1:]):
        if a<b: return False
    for k,X in r:
        if not all(map(normal,X)): return False
        if k<=K and not all(g<X[0] for g in G(k,X[0])): return False
        if k>=T and any(c[0]>K for a in X for c in a): return False
    return True
@lru_cache(None)
def rows(n,mx):
    if n==0: return [E]
    out=[]
    for s in range(1,n+1):
        for c in pts(s,mx):
            for r in rows(n-s,mx):
                if not r or r[0]<=c: out.append((c,)+r)
    return out
@lru_cache(None)
def tups(n,l):
    if l==0: return [()] if n==0 else []
    return [(a,)+b for s in range(n+1) for a in rows(s,K) for b in tups(n-s,l-1)]
@lru_cache(None)
def pts(s,mx):
    out=[(k,(X,)) for k in range(K+1) for X in rows(s-1,TT) if normal(((k,(X,)),))]
    if mx==TT: out+=[(T+t,X) for t in range(len(ms)) for X in tups(s-1,ms[t])]
    return [c for c in out if normal((c,))]
if __name__=='__main__':
    al=sorted((Z0[0],(X,)) for s in range(SZ) for X in rows(s,TT) if normal(((0,(X,)),)))
    print('K',K,'rows',ms,'broken' if BR else '','normal points of kind 0:',len(al))
    notdown=notnormal=left=0; ex=[]
    prev=None
    for c in al:
        t=typ((c,)); 
        if t[0]=='s': f=lambda n:t[1]
        else: f=t[1]
        ws=[f(n) for n in range(NN)]
        for w in ws:
            if not w<(c,): notdown+=1; ex.append(('down',c,w))
            if not normal(w): notnormal+=1; ex.append(('normal',c,w))
        if prev is not None and not any((prev,)<=w for w in ws): left+=1; ex.append(('left',c,prev))   # the next smaller of all listed
        prev=c
    print('calls not down',notdown,'not normal',notnormal,'left out',left)
    for x in ex[:4]: print(x)
