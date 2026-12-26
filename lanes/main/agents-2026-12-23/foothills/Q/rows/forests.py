"""general forests (RoadFootReachMono.F, greatest reach for all kinds): python3 forests.py SIZE KINDS COPIES [bottom]
bottom = 0: the points of the lowest row have kind 0; otherwise any kind"""
import sys, bisect
from functools import lru_cache
from rowrank import *
def fstep(r, n):
    """call with n: r = tuple of (kind, contents)"""
    path = []; X = r                                  # path: (row before the point, kind), the outermost first
    while X[-1][1]: path.append((X[:-1], X[-1][0])); X = X[-1][1]
    S, k = X[:-1], X[-1][0]
    def plug(ps, X):
        for P, q in reversed(ps): X = P + ((q, X),)
        return X
    if k == 0:
        if not path: return S
        P, q = path[-1]
        return plug(path[:-1], P + ((q, S),) * (n + 1))
    i = len(path)
    while i and path[i - 1][1] >= k: i -= 1
    Y = S
    for _ in range(n): Y = S + ((k - 1, plug(path[i:], Y)),)
    return plug(path[:i], plug(path[i:], Y))
def forests(m, K):
    @lru_cache(None)
    def f(n):
        if n == 0: return ((),)
        return tuple(S + ((k, c),) for a in range(n) for S in f(a) for k in range(K) for c in f(n - 1 - a))
    return f
if __name__ == "__main__":
    M, K, N, b = map(int, sys.argv[1:5])
    f = forests(M, K)
    W = [r for n in range(1, M + 1) for r in f(n) if b or all(k == 0 for k, c in r)]
    V = {w: nf(w) for w in W}; vals = sorted(set(V.values())); rep = {}
    for w in W: rep.setdefault(V[w], w)
    b1 = b2 = 0
    for w in W:
        x = V[w]; mx = ()
        for n in range(N + 1):
            y = nf(fstep(w, n)); mx = max(mx, y)
            if not y < x: b1 += 1; (b1 < 5) and print("not down", w, n, "nf", x, "->", y); break
        i = bisect.bisect_left(vals, x)
        if i and vals[i - 1] > mx: b2 += 1; (b2 < 5) and print("left out", w, "nf", x, "best", mx, "below", rep[vals[i - 1]], vals[i - 1])
    print(f"forests size<={M} kinds<{K} copies<={N} bottom {'any' if b else 0}: {len(W)} forests, {len(vals)} ranks; not down {b1}, left out {b2}", flush=True)
