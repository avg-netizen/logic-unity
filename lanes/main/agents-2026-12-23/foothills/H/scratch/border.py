"""Small tests for the table of the border (foothills H). Exact finite searches."""
from itertools import combinations
bad = 0; n_tests = 0
def check(c, msg):
    global bad, n_tests
    n_tests += 1
    if not c: bad += 1; print("BAD", msg)

# (a) equivalence relations: chains of crossing classes, triples at both ends, are an antichain
def chain(n):
    """word of class names: classes 0..n-1, class i crosses exactly i-1 and i+1; ends have 3 points"""
    # interval i = [2i, 2i+3]; third points of the ends lie outside everything else
    pts = [(-1, 0)] + [(2*i, i) for i in range(n)] + [(2*i+3, i) for i in range(n)] + [(2*n+5, n-1)]
    return [c for _, c in sorted(pts)]
def embeds(p, q):
    """is the pattern p (word of class names) a sub-pattern of q, with classes kept apart"""
    def go(i, j, m, used):
        if i == len(p): return True
        for k in range(j, len(q) - (len(p) - i) + 1):
            if p[i] in m:
                if m[p[i]] == q[k] and go(i+1, k+1, m, used): return True
            elif q[k] not in used:
                if go(i+1, k+1, {**m, p[i]: q[k]}, used | {q[k]}): return True
        return False
    return go(0, 0, {}, frozenset())
C = {n: chain(n) for n in range(3, 9)}
for a in C:
    for b in C: check(embeds(C[a], C[b]) == (a == b), ("chain", a, b))
# in a sum of several chains only the summands occur
for S in [(3, 5), (4, 6), (3, 4, 7)]:
    w = []; off = 0
    for n in S: w += [c + off for c in C[n]]; off += n
    for a in range(3, 8): check(embeds(C[a], w) == (a in S), ("sum", a, S))

# (b) submonoids of omega^3: direct search with triples against the criterion of shows_iff
def add(x, y):
    if y[0] > 0: return (x[0]+y[0], y[1], y[2])
    if y[1] > 0: return (x[0], x[1]+y[1], 0)
    return x
import random
random.seed(1)
B = 14
for _ in range(60):
    D = {a for a in range(B) if random.random() < .35}
    M = [(n, a, r) for n in range(3) for a in range(B) for r in (0, 1) if r == 0 or (n > 0 and a in D)]
    dbl = lambda s, x: any(y > x and add(x, s) == add(y, s) for y in M)
    for k in (1, 2, 3, 4):
        real = False
        for s in M:
            if s == (0, 0, 0): continue
            for x in M:
                if add(s, x) != x or not dbl(s, x): continue
                y = add(x, s); z = y
                for _i in range(k): z = add(z, s)
                if y in M and z in M and dbl(s, y) and dbl(s, z): real = True
        want = any(a in D and a+t in D and a+t+k*t in D for a in range(B) for t in range(1, B))
        check(real == want, ("omega3", D, k))

# (c) one weakly increasing map: two forks at distance n
for _ in range(60):
    D = sorted(a for a in range(20) if random.random() < .3)
    pts = sorted([(i, 0) for i in range(24)] + [(i, 1) for i in D])
    f = {p: (p[0]+1, 0) for p in pts if p[0] < 23}
    ks = sorted(f)
    check(all(f[ks[i]] <= f[ks[i+1]] and ks[i] < f[ks[i]] for i in range(len(ks)-1)), "increasing")
    fork = lambda p: p in f and any(q != p and q in f and f[q] == f[p] for q in pts)
    for n in range(1, 12):
        real = False
        for p in ks:
            q = p
            for _i in range(n): q = f.get(q)  if q else None
            if q and fork(p) and fork(q): real = True
        check(real == any(a+n in D for a in D), ("fork", D, n))
print(n_tests, "tests,", bad, "bad")
