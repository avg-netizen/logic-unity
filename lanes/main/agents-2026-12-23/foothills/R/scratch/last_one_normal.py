import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'.')
from functools import lru_cache
import last_one as one2
from itertools import product
def gp(j,X):
    out=[]
    for k,x in X:
        if k==j: out.append(x)
        if k>j: out+=gp(j,x)
    return out
@lru_cache(None)
def nd(X): return all(nd(x) and all(y<x for y in gp(k,x)) for k,x in X) and all(a>=b for a,b in zip(X,X[1:]))
@lru_cache(None)
def forests(n,b):
    if n==0: return [()]
    return [S+((k,X),) for a in range(n) for S in forests(a,b) for X in forests(n-1-a,b) for k in range(b+1)]
def depth(T,X):  # chain of T points
    def f(X): # returns (max depth anywhere, chain at top)
        md=ch=0
        for k,x in X:
            m,c=f(x)
            c=c+1 if k==T else 0
            md=max(md,m,c); ch=max(ch,c)
        return md,ch
    return f(X)[0]
def maxT(T,X):
    # nesting with kinds >= T consecutive
    return depth(T,X)
for K,N in ((0,8),(1,7),(2,6)):
    T=K+1; v=one2.rule([99]*K+[1])


    bad=tot=dm=big=0;ex=[]
    for n in range(1,N):
        for X in forests(n,T):
            r=((0,X),); t=v(r); tot+=1
            if not nd(t):
                bad+=1
                if len(ex)<4: ex.append((r,t))
            dm=max(dm,depth(T,t))
            pass
    print(K,tot,'not normal',bad,'depth',dm); print(*ex,sep='\n')
