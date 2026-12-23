# numbers for the note: marks against ranks below limR, and rows with five entries in the cones of the six roots
from un import *
import random
def mark(r): return (len(r[0])==5 and r[0][:3]==(0,1,2)) or (len(r[0])==3 and r[0][0]>=3)
def marks(p): return sum(mark(r) for r in p)
for a in (3,):
    R=base+(((0,1,2,3,4),2),((3,4,5),1),((0,2,4,5,6),2),((0,1,2,a,6,7),3))
    n=bad=0
    for m in range(4):
        p=step(R,m)
        for _ in range(4000):
            if case(p)=='limit': break
            n+=1; bad+= sr(rank(p))!=str(marks(p))
            if case(p)=='zero':break
            p=step(p,0)
    print('limR with',a,'tapes',n,'rank differs from marks',bad)
c=0
for r in (((2,3,4),1),((0,2,3,4),1),((1,2,3,4),1)):
    for a in (3,4):
        R=base+(r,((0,1,3,4,5),2),((0,1,2,a,5,6),3));rng=random.Random(5)
        for t in range(20):
            p=R
            for n in range(200):
                k=case(p)
                assert k!='successor'
                if n>=2: assert all(len(x[0])!=5 for x in p)
                c+=1
                if k=='zero' or len(p)>250:break
                p=step(p,rng.choice((0,0,1)) if k=='limit' else 0)
print('tapes of the six cones',c,'no successor, no row of five after two calls')
