"""One kind with a finite limit m, kinds 0 and 1.  path = rows r0, r1, ..., each the contents of the last child (kind 1) of the one before.
Depth d <= m: points of kind 1 are open (their leaves reach the outside).  Depth m+1: a point of kind 1 reaches only r1; it is closed, with value
(0, value of r1 cut there), and it is pending: a later child y in a row at depth d >= 2 of the same chain copies the point around it and raises it:
  d = 2, y of kind 0 or closed: to (0, value of r1 cut at y), y itself is not written;
  d = 2, y open:                to the open point (1, ()), and y is written only if it has contents;
  d >= 3:                       to (1, ()), and y is written as usual.
After (1, ()) the point is not pending any more."""
from functools import lru_cache
from leandef_ops import add, later, put
NO = ((), False)
W = (1, ())
def rule(lim):
    m, = lim
    def cut(path):
        r = path[-1]
        for q in reversed(path[:-1]): r = q[:-1] + ((1, r),)
        return r
    def app(o, c, depth, drop=False):
        """put c at the end of the row that lies `depth` levels down along last children (drop: in place of its last child)"""
        if depth == 0: return add(o[:-1] if drop else o, c)
        return put(o[:-1], (1, app(o[-1][1], c, depth - 1, drop)), NO)
    @lru_cache(None)
    def E(path):
        """value of the last row; seen contents of kind 0; pending point (p, f): the last child p levels down, closed on the row r_f; or None"""
        r = path[-1]; d = len(path) - 1
        if not r: return (), NO, None
        o, s, p = E(path[:-1] + (r[:-1],)); k, Z = r[-1]
        f = d - m if m is not None else 0                       # a leaf at depth d reaches out of r_f; f >= 1: closed there
        shut = f >= 1 and k == 1 and (m <= 1 or not Z)
        if shut and m <= 1 or k == 0 and p and d == p[1] + 1:
            g = f if shut else p[1]
            x = E((cut(path[g:]),))[0]; i = p[0] if p and p[1] == g else 0
            return app(o, (0, x), i), later(s, (x, True)), (i, g)
        if p and d > p[1]:
            o = app(o, W, p[0], True)
            if d == p[1] + 1 and not Z: return o, later(s, NO), None
        if shut:
            x = E((cut(path[f:]),))[0]; return add(o, (0, x)), later(s, (x, True)), (0, f)
        if k == 0:
            x = E((Z,))[0]; return put(o, (0, x), (x, True) if d == 0 else NO), later(s, (x, True)), None
        x, z, q = E(path + (Z,))
        return put(o, (1, x), z if d == 0 else (x, True)), later(s, z), None if q is None else (q[0] + 1, q[1])
    def key(r):
        o = ()
        for k, Z in r: o = add(o, (0, E((Z,))[0]))
        return o
    return key
