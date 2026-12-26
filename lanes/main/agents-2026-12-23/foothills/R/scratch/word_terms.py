"""Values of words (lane C, RoadFootRowAll) and Buchholz's terms: python3 word_terms.py SIZE MAXKIND (use ulimit -v). NOTE.md, sections 23 to 25."""
# terms = tuples of (kind, term), falling, compared as tuples (kind first, then contents; beginning smaller)
import sys, itertools
from functools import lru_cache
N=int(sys.argv[1]); KM=int(sys.argv[2])
size=lambda X: sum(1+size(Z) for _,Z in X)
@lru_cache(None)
def gp(j,X):
    r=set()
    for k,Z in X:
        if k==j: r.add(Z)
        elif k>j: r|=gp(j,Z)
    return frozenset(r)
@lru_cache(None)
def gi(j,X):
    r=set()
    for k,Z in X:
        if k>=j: r.add(Z); r|=gi(j,Z)
    return frozenset(r)
def rows(n,elems):  # falling rows of total size n; elems[s] = elements of size s
    out=[]
    def go(n,last,acc):
        if n==0: out.append(tuple(acc)); return
        for s in range(1,n+1):
            for e in elems[s]:
                if last is None or e<=last: go(n-s,e,acc+[e])
    go(n,None,[])
    return out
# C's normal rows: contents of a kind-k point have kinds <= k+1, Gp k < contents
def build(kindok,g,maxk):
    # elems[k][s]
    el={k:{s:[] for s in range(1,N+1)} for k in range(maxk+1)}
    for s in range(1,N+1):
        for k in range(maxk+1):
            pool={t:[e for kk in range(maxk+1) if kindok(k,kk) for e in el[kk][t]] for t in range(1,s)}
            for Z in rows(s-1,pool) if s>1 else [()]:
                if all(x<Z for x in g(k,Z)): el[k][s].append((k,Z))
    return el
C=build(lambda k,kk: kk<=k+1,gp,N)
B=build(lambda k,kk: kk<=KM,gi,KM)
@lru_cache(None)
def phi(j,X):
    if not X: return ()
    img=[(k,phi(k,Z)) for k,Z in X]
    if X[0][0]==j+1:
        z=img[0][1]; M=tuple(c for c in z if c[0]>=j+2)
        if M:
            return M+tuple(img[1:] if z==M else img)
    return tuple(img)
@lru_cache(None)
def inv(j,t):
    if not t: return ()
    M=tuple(c for c in t if c[0]>=j+2); low=t[len(M):]
    if M and not (low and low[0][0]==j+1 and low[0][1]!=M and tuple(c for c in low[0][1] if c[0]>=j+2)==M):
        low=((j+1,M),)+low
    return tuple((k,inv(k,z)) for k,z in low)
c0=[e for s in range(1,N+1) for e in C[0][s]]; b0=[e for s in range(1,N+1) for e in B[0][s]]
print(len(c0),len(b0))
c0.sort(); im=[(0,phi(0,Z)) for _,Z in c0]
print('monotone',all(a<b for a,b in zip(im,im[1:])),'normal',all(all(x<t for x in gi(0,t)) for _,t in im), 'back', all(inv(0,t)==Z for (_,Z),(_,t) in zip(c0,im)))
def nrmC(k,Z): return all(kk<=k+1 and nrmC(kk,z) for kk,z in Z) and all(a>=b for a,b in zip(Z,Z[1:])) and all(x<Z for x in gp(k,Z))
print('inverse normal and back',sum(not(nrmC(0,inv(0,t)) and phi(0,inv(0,t))==t) for _,t in b0),'of',len(b0))
# the forest read from the left
@lru_cache(None)
def dat(j,X):   # (v_j, s_j) of a row, reading from the left, as in RoadFootRowAll
    if not X: return ((),((),False))
    S=X[:-1]; k,Z=X[-1]; V,sS=dat(j,S)
    m=((),False) if k<j else (dat(j,Z)[0],True) if k==j else dat(j,Z)[1]
    e=(k,dat(k,Z)[0]) if k<=j+1 else (j+1,dat(j+1,X)[0])
    A=tuple(c for c in V if c>=e)+(e,)
    if m[0]<A: r=A
    elif m[1] and all(c>=e for c in m[0]): r=m[0]
    else:
        r=m[0]
        while r and r[-1]<e: r=r[:-1]
        r=r+(e,)
    s=(sS[0],False) if m[0]<=sS[0] else m
    return (r,s)
b0=[e for s in range(1,N+1) for e in B[0][s]]
c0=[e for s in range(1,N+1) for e in C[0][s]]
print('C-normal is its own value',sum(dat(0,Z)[0]!=Z for _,Z in c0),'of',len(c0))
print('term as word has itself as term',sum(phi(0,dat(0,t)[0])!=t for _,t in b0),'of',len(b0))
