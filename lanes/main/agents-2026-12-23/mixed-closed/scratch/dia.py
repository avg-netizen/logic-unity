"""dia.py: complete row diagrams of all finite sets, no closure: is there a least copy? smallest examples without one. usage: dia.py N B S"""
import sys, itertools
from clo import *
D={}
for n in range(1,S+1):
    for X in itertools.combinations(range(B),n): D.setdefault((n,diagram(X)),[]).append(X)
le=lambda a,b: all(p<=q for p,q in zip(a,b))
out=[]
for (n,d),v in D.items():
    g=tuple(min(x[i] for x in v) for i in range(n))
    if g in v: continue
    mi=[x for x in v if not any(y!=x and le(y,x) for y in v)]
    out.append((max(m[-1] for m in mi),n,sorted(d),mi))
out.sort(key=lambda t:(t[0],t[1]))
print('diagrams',len(D),'without least copy',len(out),'(minimal copies are exact: all smaller tuples were tested)')
for o in out[:10]: print(o)
