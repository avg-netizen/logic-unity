"""Test of the lower bound: forests with labels 0..k-1 on all points, coverings (strictly increasing, ancestors kept, labels kept).
Value: v(forest) = natural sum of the v(tree); v(c(F)) = phi_c(v(F)), read without fixed points.
Asks: does 'F is covered by G' give v(F) <= v(G)?     Usage: veblen_forests.py LABELS SIZE_F SIZE_G"""
import sys,itertools
from functools import lru_cache,cmp_to_key
@lru_cache(None)
def forests(n,k):
    if n==0: return [()]
    return [((c,a),)+b for m in range(n) for c in range(k) for a in forests(m,k) for b in forests(n-1-m,k)]
@lru_cache(None)
def val(F): return tuple(sorted(((c,val(a)) for c,a in F),key=cmp_to_key(cmpp),reverse=True))
def cmpv(a,b):
    for x,y in zip(a,b):
        r=cmpp(x,y)
        if r: return r
    return (len(a)>len(b))-(len(a)<len(b))
@lru_cache(None)
def cmpp(p,q):
    (c,a),(d,b)=p,q
    if c==d: return cmpv(a,b)
    if c<d: return -1 if cmpv(a,(q,))<0 else 1
    return -cmpp(q,p)
def points(F):
    out=[]
    def go(F,anc):
        for c,a in F:
            i=len(out); out.append((c,anc)); go(a,anc|{i})
    go(F,frozenset()); return out
def covers(P,Q):
    f=[]
    def go(i,lo):
        if i==len(P): return True
        need={f[a] for a in P[i][1]}
        for y in range(lo,len(Q)-(len(P)-i)+1):
            if Q[y][0]==P[i][0] and need<=Q[y][1]:
                f.append(y)
                if go(i+1,y+1): return True
                f.pop()
        return False
    return go(0,0)
k,a,b=map(int,sys.argv[1:4]); A=[F for n in range(a+1) for F in forests(n,k)]; B=[F for n in range(b+1) for F in forests(n,k)]
pa=[(points(F),val(F),F) for F in A]; pb=[(points(F),val(F),F) for F in B]; c=bad=0
for p,v,F in pa:
    for q,w,G in pb:
        if len(p)<=len(q) and covers(p,q):
            c+=1
            if cmpv(v,w)>0:
                bad+=1
                if bad<4: print('BAD',F,G)
print('labels',k,'forests',len(A),len(B),'coverings',c,'failures',bad)
