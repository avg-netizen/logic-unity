"""one.py: do the calls of the one tape F = S(2,3,4,5)(0,1,2,4,5,6)/3 reach tapes that simulate matrices with any number of rows?
F's call m is the starter with 2^(m+1) rows (2,3,i,i+1).  Reading ("bands"; idea of the outside embedding of BMS below I[0][1], other index for matrix row 0):
A row r of X with visible entries A, step l has q = len(A)-l-1 ports, U = A[:q+1], V = A[l:], pivot U[q]; Pa(r) = A[-2].
X carries P, columns j, height <= h+1 (matrix rows 0..h), by bands v[j][0..h], v[j][0] = Pa(v[j][1]), if for each column j
 row 0, parent c:       v[c][1] is a proper Pa-ancestor of v[j][1]
 row k >= 1, parent c:  row v[j][k] of X has k ports, U = v[c][0..k], V = v[j][0..k]."""
import random
from carry import *
def split(X, r):
    a, l = X[0][r - 1][:-1], X[1][r - 1]; q = len(a) - l - 1; return q, a[:q + 1], a[l:]
def Pa(X, r): a = X[0][r - 1][:-1]; return a[-2] if len(a) > 1 else 0
def cut(X, r): return X[0][:r], X[1][:r]
def check(X, P, v, h):
    for j, col in enumerate(P):
        if v[j][0] != Pa(X, v[j][1]): return 'start of band %d' % j
        if any(a >= b for a, b in zip(v[j], v[j][1:])): return 'band %d not increasing' % j
        if j and v[j - 1][h] >= v[j][1]: return 'bands %d overlap' % j
        for k, c in enumerate(col):
            if k == 0:
                x = Pa(X, v[j][1])
                while x > v[c][1]: x = Pa(X, x)
                if x != v[c][1]: return 'row 0 of %d' % j
            else:
                q, U, V = split(X, v[j][k])
                if (q, list(U), list(V)) != (k, v[c][:k + 1], v[j][:k + 1]): return 'port %d of %d: %s' % (k, j, ((q, U, V), v[c], v[j]))
def expand(P, n):
    L = P[-1]; x = len(P) - 1; S = [list(c) for c in P[:-1]]
    if not L: return S
    c = L[-1]; t = len(L) - 1; w = x - c
    for b in range(1, n + 1):
        for i in range(c, x):
            if i == c: S.append([y + (b - 1) * w if y >= c else y for y in L[:t]] + P[c][t:])
            else: S.append([y + b * w if y >= c else y for y in P[i]])
    return S
def step(X, P, v, h, m, st):
    """one Call of P, replayed by calls and cuts of X.  Returns X', P', v'."""
    x = len(P) - 1; L = P[-1]
    if not L: st['zero'] += 1; return cut(X, v[x - 1][h]) if x else None, P[:-1], v[:-1]
    c = L[-1]; k = len(L) - 1
    if k == 0:
        r = v[x][1]; X = cut(X, r)
        while Q.case(X) != 'limit' or Pa(X, r) != v[c][1]:
            if Pa(X, r) != v[c][1]: r = Pa(X, r); X = cut(X, r); st['down'] += 1
            else:
                assert Q.case(X) == 'M', Q.case(X); X = cut(Q.M(X), r); st['M before limit'] += 1
        n, d = 2 ** m - 1, r - v[c][1]; st['limit'] += 1; Y = Q.E(X, m)
        n = min(n, (len(Y[0]) - r + 1) // d)
        new = [[y + b * d if y >= v[c][1] else y for y in v[i]] for b in range(1, n + 1) for i in range(c, x)]
        # the last copy may be incomplete; only full columns are kept
        assert n >= 1, ('no copy', len(Y[0]), r, d)
        R = expand(P, n)
    else:
        r = v[x][k]; X = cut(X, r); assert Q.case(X) == 'M', Q.case(X); st['M'] += 1
        Y = Q.M(X); d = r - v[c][k]; w = v[c]
        new = [v[x][:k] + [y + d for y in w[k:]]] + [[y + d if y >= w[k] else dict(zip(w, v[x])).get(y, y) for y in v[i]] for i in range(c + 1, x)]
        R = expand(P, 1)
    v = v[:-1] + new
    return Y, R, v
def first(m):
    """from the starter m to a tape that carries [[],[0]*(h+1)]"""
    X = start(m)
    for _ in range(m): X = Q.M(X)
    # last row with the largest number of ports and U = beginning of the skeleton
    r = max(range(1, len(X[0]) + 1), key=lambda r: (split(X, r)[0] if split(X, r)[1][0] == 0 else -1, -r))
    n, U, V = split(X, r); X = cut(X, r); d = r - U[n]; Y = Q.M(X); h = n - 1
    V = list(V[:h + 1]); return Y, [[], [0] * (h + 1)], [V, [y + d for y in V]], h
if __name__ == '__main__':
    for m in range(3, 10):
        X, P, v, h = first(m); e = check(X, P, v, h); print('starter', m, 'after', m + 1, 'calls and a cut: matrix rows', h + 1, 'tape rows', len(X[0]), 'bands', v if m < 6 else '', e or 'ok', flush=True)
    rng = random.Random(4); st = dict.fromkeys(('zero', 'limit', 'M', 'down', 'M before limit'), 0); n = 0; bad = []
    t0 = time.time()
    while time.time() - t0 < 45 and len(bad) < 5:
        X, P, v, h = first(rng.randint(3, 7))
        for i in range(25):
            if not P or len(X[0]) > 500 or len(P) < 2: break
            old = P, v
            try: X, P, v = step(X, P, v, h, rng.choice((1, 2, 2, 3)), st); e = check(X, P, v, h)
            except AssertionError as a: e = 'assert %s' % (a,)
            if e: bad.append((h, i, old, e)); break
            n += 1
    print('steps', n, st, 'failures', len(bad))
    for b in bad: print(str(b)[:900])
