"""Lists of 0, 1 and none, with limits 1 only above the last kind without limit: words -> words without limits, child by child.
u[0] = 0 < u[1] < ... : the kinds without limit (0 counts as one); block a = {u[a], ..., u[a+1]-1}; the other kinds are local.  W_a = (a+1)().
S a : contents of a point of kind u[a], also the closed reading of level a.       u[b] -> b(S b), behind the beginning of block b-1 if b > a;
      local j of block b: b < a: closed, b(S b (row));  b >= a: (b+1)(T j).
T k : contents of a local point k of block a: u[b] with b <= a -> b(S b); local j of a lower block: closed, b(S b (row)); all others as in translate3.py with K = a."""
import sys
from functools import lru_cache
from test_words import words
from totest import test
def tr(lim):
    n = len(lim); L = [None] + list(lim); u = [0] + [i for i in range(1, n + 1) if L[i] is None]; B = len(u); end = u + [n + 1]
    bl = [max(b for b in range(B) if u[b] <= k) for k in range(n + 1)]
    assert all(L[i] != 1 or bl[i] == B - 1 for i in range(1, n + 1))
    c = lambda a, i: sum(L[x] == 1 for x in range(u[a] + 1, min(i, end[a + 1] - 1) + 1))      # ones in block a up to i
    W = lambda a: (a + 1, ())
    def base(a, k):                      # beginning of the contents of kind k in block a, or k = u[a+1]
        if k <= u[a] + 1: return ()
        return (() if L[k - 1] else base(a, k - 1)) + ((a + 1, (W(a),) * c(a, k - 1)),)
    flag = lambda a, j, X: any(l > u[a] and c(a, min(l, j)) for l, _ in X)
    @lru_cache(None)
    def S(a, r):
        if not r: return ()
        j, X = r[-1]; q = S(a, r[:-1]); b = bl[j]
        if j == u[b]: return q + ((b, (base(b - 1, j) if b > a else ()) + S(b, X)),)
        return q + ((b, S(b, r)) if b < a else (b + 1, T(j, X)),)
    @lru_cache(None)
    def N(a, w, r):                      # closed, behind w points W_a
        if not r: return (W(a),) * w
        j, X = r[-1]; b = bl[j]; q = N(a, w, r[:-1])
        if j <= u[a]: return q + ((b, S(b, X) if j == u[b] else S(b, r)),)
        return (W(a),) * w + ((a, S(a, r)),)
    @lru_cache(None)
    def T(k, r):
        a = bl[k]
        if not r: return base(a, k)
        j, X = r[-1]; q = T(k, r[:-1]); b = bl[j]
        if j <= u[a]: return q + ((b, S(b, X) if j == u[b] else S(b, r)),)
        e = c(a, min(j, k))
        if e and j <= k and L[j] == 1 and not flag(a, j, X): return q + ((a + 1, N(a, e - 1, X)),)
        return q + ((a, S(a, r)) if e == 0 else (a + 1, (W(a),) * (e - 1) + ((a, S(a, r)),)),)
    return lambda r: S(0, r)
if __name__ == "__main__":
    lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]; test(tr(lim), lim, words(int(sys.argv[1]), len(lim) + 1), show=2)
