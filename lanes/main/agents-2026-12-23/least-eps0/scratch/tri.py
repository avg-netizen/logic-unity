"""The invariant with triples (x,y,y+1)(x,y,y+1,y+2)(x,y,y+1,y+2,y+3), and the map F that writes (y+1,y+2,y+3) for the 5-row."""
import sys
from inv import *
def tri(p):
    for k,s in enumerate(p):
        if len(s)<=4: continue
        if len(s)!=5: return False
        x,y=s[0],s[1]
        if k!=y+1 or s!=(x,y,y+1,y+2,y+3) or p[k-1]!=(x,y,y+1,y+2) or p[k-2]!=(x,y,y+1): return False
        if any(e in (y+1,y+2) for t in p[k+1:] for e in t): return False
    return True
def F(p): return tuple((k,k+1,k+2) if len(s)==5 else s for k,s in enumerate(p))
def check(p):
    t=p[-1]
    if len(p)==2: return True
    q=nxt(p)
    if not tri(q): return False
    if len(t)==5: return p[-1]==(0,1,2,3,4) or F(q)==F(p) and len(q[-1])==3
    a,b=copied(p),copied(F(p))
    return (a is None)==(b is None) and nxt(F(p))==F(q)
N=int(sys.argv[1]); lev=[base]
for n in range(3,N+1):
    lev=[p+(r,) for p in lev for r in rows_at(n) if tri(p+(r,))]
    print(n,len(lev),sum(not check(p) for p in lev),sum(any(len(s)==5 for s in p) for p in lev))
for last in ((0,1,4,5),(2,4,5)):
    p=base+((0,1,2,3,4),last); k=0
    while not tri(p): print(p[2:]); p=nxt(p);k+=1
    print(last,"in the class after",k,p[2:])
