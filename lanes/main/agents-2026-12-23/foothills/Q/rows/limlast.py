"""Lists of 0 and none in which the LAST kind n may have any finite limit m (kind n-1 without limit, or n = 1).
Only the value of open rows of the last block changes: the rule of limfin.py with ground kind g = n-1.  Other lists of 0 and none: limits.py."""
from functools import lru_cache
from leandef_ops import add, later, put
import limits
NO = ((), False)
def rule(lim):
    m = lim[-1]; n = len(lim); g = n - 1; W = (n, ())
    if n > 1 and m in (0, None): return limits.rule(lim)
    assert n == 1 or lim[-2] is None
    base = limits.rule(list(lim[:-1]) + [0]) if n > 1 else None
    def cut(path):
        r = path[-1]
        for q in reversed(path[:-1]): r = q[:-1] + ((n, r),)
        return r
    def app(o, c, depth, drop=False):
        if depth == 0: return add(o[:-1] if drop else o, c)
        return put(o[:-1], (n, app(o[-1][1], c, depth - 1, drop)), NO)
    @lru_cache(None)
    def E(path):
        """value of the last row; seen contents of kind g; pending point (p, f): the last child p levels down, closed on the row r_f; or None"""
        r = path[-1]; d = len(path) - 1
        if not r: return (), NO, None
        o, s, p = E(path[:-1] + (r[:-1],)); k, Z = r[-1]
        f = d - m if m is not None else 0                       # a leaf at depth d reaches out of r_f; f >= 1: closed there
        shut = f >= 1 and k == n and (m <= 1 or not Z)
        if shut and m <= 1 or k < n and p and d == p[1] + 1:
            h = f if shut else p[1]
            x = E((cut(path[h:]),))[0]; i = p[0] if p and p[1] == h else 0
            return app(o, (g, x), i), later(s, (x, True)), (i, h)
        if p and d > p[1]:
            o = app(o, W, p[0], True)
            if d == p[1] + 1 and not Z: return o, later(s, NO), None
        if shut:
            x = E((cut(path[f:]),))[0]; return add(o, (g, x)), later(s, (x, True)), (0, f)
        if k < g: return base.low(o, r), later(s, NO), None
        if k == g:
            x = E((Z,))[0]; return put(o, (g, x), (x, True) if d == 0 else NO), later(s, (x, True)), None
        x, z, q = E(path + (Z,))
        return put(o, (n, x), z if d == 0 else (x, True)), later(s, z), None if q is None else (q[0] + 1, q[1])
    top = lambda r: E((r,))[0]
    if n > 1: base = base.with_top(top); return base
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, top(Z)))
        return o
    return key
