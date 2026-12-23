# six-row unstable limit tapes with cones that need limit calls: is a tape of the forced chain of child 0 met in the cone of child 1 (bounded search, two choices at limits)
from rk import *
from collections import deque
import sys,time,collections
def forced(p,b=60,ml=120):
    out=[p]
    while case(out[-1]) in('M','del') and len(out)<b and len(out[-1])<=ml: out.append(step(out[-1],0))
    return out
def cone(p,cap,ml,J=(0,1)):
    seen={p};dq=deque([p])
    while dq and len(seen)<cap:
        q=dq.popleft()
        for j in (J if case(q)=='limit' else (0,)):
            r=step(q,j)
            if r is None or len(r)>ml or r in seen: continue
            seen.add(r);dq.append(r)
    return seen
if __name__=='__main__':
    c=collections.Counter();ex={};t0=time.time()
    for h in tapes(5):
        if stable(h): continue
        for a in range(3,6):
            L=h+(((0,1,2,a,6,7),3),);clear()
            F=forced(step(L,0));G=cone(step(L,1),1500,60)
            j=next((i for i,p in enumerate(F) if p in G),None)
            k=('met' if j is not None else 'not met, chain ends at '+case(F[-1]))
            c[k]+=1
            if j is None: ex.setdefault(k,[]).append((show(L),len(F),len(F[-1]),len(G)))
    print(dict(c),time.time()-t0)
    for k in ex:
        for e in ex[k][:12]: print('  ',k,*e)
