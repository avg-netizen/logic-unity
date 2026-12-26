"""Ordered Hydra, any head, number of copies chosen freely: a leaf at the root falls away; p(X leaf Y) becomes m >= 1 copies of p(XY)
side by side.  Asks: if y is reached from x through forests with at most CAP points, is it reached with all m <= f(|y|)?
Usage: hydra_reach.py SIZE_X SIZE_Y CAP"""
import sys
from functools import lru_cache
@lru_cache(None)
def forests(n): return ((),) if n==0 else tuple((a,)+b for m in range(n) for a in forests(m) for b in forests(n-1-m))
@lru_cache(None)
def size(F): return sum(1+size(t) for t in F)
@lru_cache(None)
def inner(F,room):
    """all pairs (m, F') by one step inside F, where a leaf of F itself falls away (m=1) and is also reported for copying"""
    out=set()
    for i,t in enumerate(F):
        if t==():
            out.add((1,F[:i]+F[i+1:]))
        else:
            for m,u in inner(t,room): out.add((m,F[:i]+(u,)+F[i+1:]))
            for j,h in enumerate(t):
                if h==():
                    u=t[:j]+t[j+1:]; k=2
                    while (k-1)*(1+size(u))<=room+1: out.add((k,F[:i]+(u,)*k+F[i+1:])); k+=1
    return frozenset(out)
def reach(x,cap,bound):
    seen={x}; todo=[x]
    while todo:
        F=todo.pop()
        for m,G in inner(F,cap-size(F)):
            if m<=bound and size(G)<=cap and G not in seen: seen.add(G); todo.append(G)
    return seen
nx,ny,cap=map(int,sys.argv[1:4]); tot=0; worst={}
for n in range(1,nx+1):
    for x in forests(n):
        full=reach(x,cap,10**9); ys=[y for y in full if size(y)<=ny and y!=x]; tot+=len(ys); left=set(ys); b=1
        while left:
            r=reach(x,cap,b); 
            for y in list(left):
                if y in r:
                    left.discard(y); s=size(y); worst[s]=max(worst.get(s,(0,))[0],b),
            b+=1
print('pairs',tot,'greatest m needed, by |y|:',{s:worst[s][0] for s in sorted(worst)})
