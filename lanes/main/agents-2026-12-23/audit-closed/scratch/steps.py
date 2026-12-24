"""steps.py MAPFILE N: is SameRows "all movements"? Compares, for all sets with n points below B, three diagrams by places:
A = rows with allowed steps (Asked), B = rows with every step, C = all partial maps of the set realized by one word with critical name in the set (graphs {(x,f x)} inside the set, closed downward).
Sets that are closed (Clo) are left out of every search for lower copies."""
import sys, itertools as I
sys.argv=[sys.argv[0]]+sys.argv[1:]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import facts
from facts import holds, allowed, maps, N
def D(X,steps): return frozenset((s,l) for n in range(3,len(X)+1) for s in I.combinations(range(len(X)),n) for l in steps(n) if holds(tuple(X[i] for i in s),l))
def dA(X): return D(X,allowed)
def dB(X): return D(X,lambda n: range(1,n-1))
def dC(X):
    pos={x:i for i,x in enumerate(X)}; g={(pos[c],frozenset((pos[x],pos[f[x]]) for x in X if x>=c and f[x] in pos)) for c in X for f in maps.get(c,())}
    return frozenset((c,s) for c,s in g if not any(c==d and s<t for d,t in g))
x,y=(0,2,3,5,6,7),(1,2,3,4,6,7)
print('the two sets: allowed steps',dA(x)==dA(y),'all steps',dB(x)==dB(y),'all partial maps',dC(x)==dC(y))
print('all steps, difference',sorted(dB(x)^dB(y))); print('partial maps, only first',sorted((c,sorted(s)) for c,s in dC(x)-dC(y)),'only second',sorted((c,sorted(s)) for c,s in dC(y)-dC(x)))
B=8
for n in range(3,7):
    S=list(I.combinations(range(B),n)); a={X:dA(X) for X in S}; b={X:dB(X) for X in S}; c={X:dC(X) for X in S}
    P=[(X,Y) for X,Y in I.combinations(S,2) if a[X]==a[Y]]
    q=[p for p in P if b[p[0]]!=b[p[1]]]; r=[p for p in P if c[p[0]]!=c[p[1]]]
    print(n,'points below',B,': pairs with the same rows',len(P),'of these differ in rows with other steps',len(q),q[:2],'differ in partial maps',len(r),r[:2])
