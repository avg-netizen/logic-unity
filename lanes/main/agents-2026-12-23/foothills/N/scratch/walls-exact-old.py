# The values of section 27 (walls-size4.py): which smaller values are left out by the calls?
import sys; sys.path.insert(0,'.'); import importlib.util
from functools import cmp_to_key
sp=importlib.util.spec_from_file_location('w','walls-size4.py'); w=importlib.util.module_from_spec(sp); sp.loader.exec_module(w)
for N in (3,4):
    V={}
    for n in range(N+1):
        for r in w.forests(n): V.setdefault(w.B(r) and w.v(r),[]).append(r)
    L=sorted(V,key=cmp_to_key(w.ct)); left=0; ex=[]
    for q,v in enumerate(L):
        for r in V[v]:
            if r and not any(w.ct(w.v(y),L[q-1])>=0 for y in w.calls(r,range(7))): left+=1; ex.append((r,V[L[q-1]][0]))
    print('section 27 values: at most',N,'points, values',len(L),'starts',sum(map(len,V.values()))-1,'left out',left)
    for r,p in ex[:14]: print('  ',w.show(r),'skips',w.show(p))
f=lambda *a:a
a=((0,((2,()),)),); b=((2,()),); print('0(2) and 2 have the same value:',w.ct(w.v(a),w.v(b))==0)
