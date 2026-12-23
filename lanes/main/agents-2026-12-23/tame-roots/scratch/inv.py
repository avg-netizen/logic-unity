# what tapes are met in the cones of the eight five-row roots: kinds of rows, calls, first successor
from un import *
import collections,random
roots=[h+(((0,1,2,a,5,6),3),) for h in tapes(4) if not stable(h) for a in (3,4)]
for R in roots:
    rng=random.Random(1);c=collections.Counter();heads=collections.Counter();last=collections.Counter()
    seen=0
    for t in range(40):
        p=R
        for n in range(400):
            k=case(p);c[k]+=1
            if k=='zero' or len(p)>250:break
            r,l=p[-1];last[(k,len(r),l,r[:3]==(0,1,2))]+=1
            p=step(p,rng.choice((0,0,1)) if k=='limit' else 0)
    print(show(R),dict(c));print('    ',sorted(last.items(),key=str))
