"""Steps of the ordered Hydra: yields (root, m, F'); root = the leaf stood at the root."""
from functools import lru_cache
@lru_cache(None)
def forests(n): return ((),) if n==0 else tuple((a,)+b for m in range(n) for a in forests(m) for b in forests(n-1-m))
@lru_cache(None)
def size(F): return sum(1+size(t) for t in F)
@lru_cache(None)
def steps(F,room,top=True):
    out=set()
    for i,t in enumerate(F):
        if t==():
            if top: out.add((True,1,F[:i]+F[i+1:]))
        else:
            for r,m,u in steps(t,room,False): out.add((False,m,F[:i]+(u,)+F[i+1:]))
            for j,h in enumerate(t):
                if h==():
                    u=t[:j]+t[j+1:]; k=1
                    while (k-1)*(1+size(u))<=room+1: out.add((False,k,F[:i]+(u,)*k+F[i+1:])); k+=1
    return frozenset(out)
