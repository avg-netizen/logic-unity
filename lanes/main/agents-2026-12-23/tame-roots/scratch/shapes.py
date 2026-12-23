# which row shapes (any row, not only the last) occur in the cones of the six roots with a row 3 of step 1
from un import *
import collections,random
def sh(r,i):
    s,l=r
    return (len(s),l,s[:3]==(0,1,2))
roots=[h+(((0,1,2,a,5,6),3),) for h in tapes(4) if not stable(h) for a in (3,4)]
for R in roots:
    rng=random.Random(2);c=collections.Counter();ex={}
    for t in range(25):
        p=R
        for n in range(300):
            k=case(p)
            for i,r in enumerate(p[2:],3):
                z=sh(r,i);c[z]+=1
                ex.setdefault(z,r)
            if k in('zero','successor') or len(p)>250:break
            p=step(p,rng.choice((0,0,1)) if k=='limit' else 0)
        step.cache_clear()
    print(show(R))
    for z in sorted(c):print('   ',z,c[z],ex[z])
