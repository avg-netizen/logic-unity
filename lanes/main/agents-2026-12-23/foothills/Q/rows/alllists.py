"""Every list of 0, 1 and none: words -> words without limits, by recursion on the word.  python3 alllists.py LEN LIST
Blocks as in blocks.py: u[0] = 0 < u[1] < ... the kinds without limit (0 counts), block a = {u[a], ..., u[a+1]-1}, the others local; W_a = (a+1)().
Readings of a row: ('S', a) contents of a point of kind u[a], ('T', k) of a local kind k, ('N', a, w) closed on level a behind w points W_a.
A row stands in a point; state st[b] for each lower block b:
 1 = a leaf of block b that passes this point is out;  2, 3 = it lands in a row that is itself in a point of kind >= u[b+1]
 (3: the inner of the two points has the greater kind; then points of level b+1 keep the beginning that they have in state 1).
Closing (2, 3): behind the last child of kind >= u[b+1], if a local j of block b with a limit 1 at most j occurs: only b(S b (the row outside)).
Raising: a point that opens level y >= a+2 in a row read by S a, with limits 1 in between, is a point of level a+1 that contains the whole row, read one level higher."""
import sys
from functools import lru_cache
from test_words import words
from totest import test
def tr(lim):
    n = len(lim); L = [None] + list(lim); u = [0] + [i for i in range(1, n + 1) if L[i] is None]; B = len(u); end = u + [n + 1]
    bl = [max(b for b in range(B) if u[b] <= k) for k in range(n + 1)]
    c = lambda a, i: sum(L[x] == 1 for x in range(u[a] + 1, min(i, end[a + 1] - 1) + 1))
    W = lambda a: (a + 1, ())
    def base(a, k):
        if k <= u[a] + 1: return ()
        return (() if L[k - 1] else base(a, k - 1)) + ((a + 1, (W(a),) * c(a, k - 1)),)
    flag = lambda a, j, X: any(l > u[a] and c(a, min(l, j)) for l, _ in X)
    pre = lambda b, st: (W(b - 1),) * c(b - 1, n) if b and b - 1 < len(st) and st[b - 1] in (1, 3) else ()
    def two(a, j, rd):
        k2 = rd[1] if rd[0] == 'T' else u[rd[1]]
        return tuple(3 if j > u[d + 1] and j > k2 else 2 for d in range(a))
    @lru_cache(None)
    def R(rd, st, r, out):
        return R1(rd, st, r, out)
    @lru_cache(None)
    def R1(rd, st, r, out):
        """out = (state of the row outside, that row up to here, its own out) for the closings, None at the bottom"""
        for b in range(len(st) - 1, -1, -1):
            if st[b] < 2: continue
            i = len(r)
            while i and r[i - 1][0] < end[b + 1]: i -= 1
            if any(bl[j] == b and c(b, j) for j, _ in r[i:]):
                q = R1(rd, st, r[:i], out)
                for d in range(b, -1, -1):
                    i = len(r)
                    while i and r[i - 1][0] < end[d + 1]: i -= 1
                    if st[d] >= 2 and any(bl[j] == d and c(d, j) for j, _ in r[i:]): q += ((d, R(('S', d), out[0][:d], out[1], out[2])),)
                return q
        kind = rd[0]; a = bl[rd[1]] if kind == 'T' else rd[1]
        if not r: return base(a, rd[1]) if kind == 'T' else (W(a),) * rd[2] if kind == 'N' else ()
        j, X = r[-1]; b = bl[j]; o = (st, r, out)
        shut = lambda b: (b, pre(b, st) + R(('S', b), st[:b], r, out))
        def q(): return R1(rd, st, r[:-1], out)
        if j == u[b] and b <= a: return q() + ((b, pre(b, st) + R(('S', b), two(b, j, rd), X, o)),)
        if b < a:                                                    # local, lower block, state 1
            e = c(b, j)
            if e and L[j] == 1 and not flag(b, j, X): return q() + ((b + 1, R(('N', b, e - 1), two(b, j, rd), X, o)),)
            return q() + (shut(b) if e == 0 else (b + 1, (W(b),) * (e - 1) + (shut(b),)),)
        if kind == 'S':
            s = two(a, j, rd) + (1,) * (b - a)
            y = (b, base(b - 1, j) + R(('S', b), s, X, o)) if j == u[b] else (b + 1, R(('T', j), s, X, o))
            top = max((d for d in range(a, y[0] - 1) if c(d, n)), default=a - 1)
            for d in range(top, a - 1, -1): y = (d + 1, base(d, u[d + 1]) + R(('S', d + 1), st + (1,) * (d + 1 - a), r[:-1], out) + (y,))
            return q() + (y,)
        if kind == 'N': return (W(a),) * rd[2] + (shut(a),)
        k = rd[1]; e = c(a, min(j, k))
        if e and j <= k and L[j] == 1 and not flag(a, j, X): return q() + ((a + 1, R(('N', a, e - 1), two(a, j, rd), X, o)),)
        return q() + (shut(a) if e == 0 else (a + 1, (W(a),) * (e - 1) + (shut(a),)),)
    return lambda r: R(('S', 0), (), r, None)
if __name__ == "__main__":
    lim = [None if x == "n" else int(x) for x in sys.argv[2].split(",")]; test(tr(lim), lim, words(int(sys.argv[1]), len(lim) + 1), show=2)
