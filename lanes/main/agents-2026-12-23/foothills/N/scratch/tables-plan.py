# The game with two rows that change places (see tables-siblings.py), for both cycles of length three: longest chain for the starts 3 2^m 3.
# K = number of further copies beside a point that may be used; K = 0: raised copies only.
import sys
sys.setrecursionlimit(20000)
def less(X):
    if not X: return
    P=X[:-1]; k,Z=X[-1]; yield P
    for Y in less(Z): yield P+((k,Y),)
def spots(R,i,j,K):
    for u,(k,X) in enumerate(R):
        if k>=j+1:
            yield R[:u]
            if K:
                for Y in less(X): yield R[:u]+((k,Y),)*K
        if k==i: yield from spots(X,i,j,K)
def longest(nx,C,S,i,K):
    done={}; on=set()
    def rec(x):
        if x in done: return done[x]
        if x in on: raise SystemExit('a position returns: '+repr(x))
        on.add(x); C,S,i=x; j=nx[i]
        b=max((1+rec((S+((i,T),)*max(1,K),T,j)) for T in set(spots(C,i,j,K))),default=0)
        on.discard(x); done[x]=b; return b
    return rec((C,S,i))
for name,nx in (('0>1>2>0',{1:0,2:1,0:2}),('0>2>1>0',{2:0,0:1,1:2})):
    for K in (0,1,2):
        r=[]
        for m in range(7):
            R=tuple((k,()) for k in [3]+[2]*m); r.append(1+longest(nx,R,R,2,K))
        print(name,'K',K,'start 3 2^m 3, m = 0..6:',*r)
