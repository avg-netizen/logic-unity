# non-tame valid tapes with at most five rows
from un import *
def tame(p):
    while True:
        if stable(p): return True
        c=case(p)
        if c=='limit': return False
        if c in('zero','M'): return True
        p=p[:-1]
for n in (3,4,5): 
    b=[p for p in tapes(n) if not tame(p)]
    print(n,'rows',sum(1 for _ in tapes(n)),'valid, not tame',len(b))
    for p in b: print('  ',show(p))
