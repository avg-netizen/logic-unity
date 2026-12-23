# unstable roots that pass the test, and their (guessed) ranks; needs ../../unstable-roots/scratch
import sys; sys.path.insert(0,'../../unstable-roots/scratch')
from ord import *
from collections import Counter
def tame(p):
    while not stable(p):
        c=case(p)
        if c=='limit': return False
        if c in('zero','M'): return True
        p=p[:-1]
    return True
for n in (3,4,5):
    C=Counter();best=None;uns=0;fail=0;hard=0
    for p in tapes(n):
        if stable(p): continue
        uns+=1
        if not tame(p): fail+=1; continue
        try: r=rk(p,3000)
        except (Hard,RecursionError): hard+=1; continue
        C[so(r)]+=1
        if best is None or r>best[0]: best=(r,p); print(n,so(r),show(p),flush=True)
    print(n,'unstable',uns,'fail the test',fail,'no guess',hard,C.most_common(12),flush=True)
