"""values for lists none,...,none,1 (K kinds without bound, then bound 1).  T = K+1 the last kind.
v(j,r): contents of a point of kind j, for j < T: children of kind <= j+1; j = -1: the ground.  top(r): contents of a point of kind T:
children of kind <= T, a child of kind T is (T, v(T-2, row up to it)) -- closed to what a point of kind T-1 below shows."""
import sys
sys.dont_write_bytecode=True
Q='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/foothills/Q/rows'
sys.path.insert(0,Q)
from functools import lru_cache
from leandef_ops import add,later,put
NO=((),False)
def rule(lim):
    T=len(lim)
    @lru_cache(None)
    def v(j,r):
        if not r: return ()
        k,Z=r[-1]; V=v(j,r[:-1])
        if j==T: return add(V,(k,v(k,Z)) if k<T else (T,g(r)))
        e=(k,v(k,Z)) if k<=j+1 else (j+1,v(j+1,r))
        return put(V,e,m(j,r[-1])) if j>=0 else add(V,e)
    @lru_cache(None)
    def g(r):
        if not r: return ()
        k,Z=r[-1]
        return add(g(r[:-1]),(k,v(k,Z)) if k<T else (T-1,v(T-1,r)))
    @lru_cache(None)
    def s(j,r): return later(s(j,r[:-1]),m(j,r[-1])) if r else NO
    def m(j,y):
        k,Z=y
        if k<j or j<0: return NO
        if k==j: return (v(j,Z),True)
        return s(j,Z)
    return lambda r: v(-1,r)
