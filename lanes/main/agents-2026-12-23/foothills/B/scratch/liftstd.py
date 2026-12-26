"""Outpost 19 without a formula.  Words reached from (0,N) are ordered by reachability, and that is the order as words: of two of them
the smaller one is reached from the greater, so ranks compare as words do.  Take such a word w = ... q(X) ..., lift: ... q(T p(X)) ...,
kind p >= kind q.  If the lifted word is also reached from (0,N), compare.  python3 liftstd.py N m L P : words up to length L, lifted
words with T of at most P letters."""
import sys
from onto import words, std
from ladder import forest
def tup(F): return tuple((j,tup(S)) for j,S in F)
def unf(F,b=-1):
    o=[]
    for j,S in F: o.append(b+j); o+=unf(S,b+j)
    return o
N,m,L,P=[int(x) for x in sys.argv[1:]]
small=[()]+[((j,()),) for j in range(1,N+1)]
if P>1: small+=[((j,()),(k,())) for j in range(1,N+1) for k in range(1,j+1)]+[((j,((k,()),)),) for j in range(1,N+1) for k in range(1,N+1)]
def lifts(F,q=None):
    """all lifts of the contents of one point (kinds are jump-1)"""
    if q is not None and F:
        for T in small:
            for p in range(q,N+1):
                if all(j>=p for j,_ in T): yield T+((p,F),)
    for i,(j,S) in enumerate(F):
        for S2 in lifts(S,j): yield F[:i]+((j,S2),)+F[i+1:]
W=words(N,m,L); n=both=0; bad=[]
for w in W:
    for x in lifts(tup(forest(w))):
        y=tuple(unf(x)); n+=1
        if y<(0,N) and std(y,N,m):
            both+=1
            if y<w: bad.append((w,y))
bad.sort(key=lambda t:(len(t[0])+len(t[1]),t))
print("N",N,"m",m,"L",L,"words",len(W),"lifts",n,"both reached",both,"lowered",len(bad),bad[:4])
