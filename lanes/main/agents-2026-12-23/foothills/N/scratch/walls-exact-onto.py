# walls-exact-onto.py N M walls-exact.py: is every countable normal term with at most M symbols below psi0(eps_(Omega^2)) the value of a row C with at most N points?
import sys,importlib.util
from functools import lru_cache
N,M=int(sys.argv[1]),int(sys.argv[2])
sp=importlib.util.spec_from_file_location('w',sys.argv[3]); w=importlib.util.module_from_spec(sp); sys.argv=['x','0','0']; sp.loader.exec_module(w)
V={w.val(r) for n in range(N+1) for r in w.rowsC(n)}-{None}
UP=(('W',(w.O,w.O)),)                    # indices stay below Omega^2
@lru_cache(None)
def P(n):                                # principal terms with n symbols, in normal form
    if n<1: return ()
    o=[w.O] if n==1 else []
    for x in T(n-1):
        if len(x)==1 and w.isE(x[0]): pass
        else: o.append(('W' if w.unc(x) else 'w',x))
        if w.unc(x):
            if not w.cnt(x) and all(w.ct(g,x)<0 for g in w.G(x)): o.append(('p',x))
            if x!=w.OM and w.ct(x,UP)<0: o.append(('E',x))
    return tuple(o)
@lru_cache(None)
def T(n): return ((),) if n==0 else tuple((p,)+x for m in range(1,n+1) for p in P(m) for x in T(n-m) if not x or w.cp(p,x[0])>=0)
BIG=(('E',UP),)
for n in range(1,M+1):
    t=[x for x in T(n) if not w.unc(x)]
    # every countable part must be hereditarily below psi0(eps_Omega^2)
    t=[x for x in t if all(w.ct(g,BIG)<0 for g in w.G(x))]
    # psi0(a): a must be a value of a row C: Omega*(..) sums; report those not reached
    miss=[x for x in t if x not in V]
    print('symbols',n,'countable terms',len(t),'not a value of a row C with at most',N,'points:',len(miss),' '.join(w.st(x) for x in miss[:6]))
