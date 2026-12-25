"""carry.py: does a tape X *carry* a matrix P (columns = lists of parents)?  Points b[j][0] < b[j][1] < ... for column j, bands one after another, such that
 port 1 with parent c:  row b[j][1] of X is the limit row (0,1,2,b[c][0],r,r+1)/3
 port k >= 2, parent c: the step map of row b[j][k] of X sends b[c][i] to b[j][i], i = 0..k.
The tape of zfc-lower (second encoding) carries P with b[j][i] = D_j + i."""
import sys, os, time; sys.dont_write_bytecode = True
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '../../../../../tracks/A-reflection-algebra/code')))
import blp as Q
S0 = (((0, 1, 2), 1), ((0, 1, 2, 3), 1), ((0, 1, 2, 3, 4), 2))
def mk(*rows): r = S0 + rows; return tuple(x for x, _ in r), tuple(l for _, l in r)
F = mk(((2, 3, 4, 5), 1), ((0, 1, 2, 4, 5, 6), 3))
def start(k): return mk(((2, 3, 4, 5), 1), *(((2, 3, 4 + i, 5 + i), 1) for i in range(1, k)))
def call(p, m):
    c = Q.case(p)
    return Q.delete(p) if c in ('del', 'successor') else Q.E(p, m) if c == 'limit' else Q.M(p) if c == 'M' else None
def smap(X, r):
    s, l = X[0][r - 1], X[1][r - 1]; a = s[:-1]; return {a[i]: a[i + l] for i in range(len(a) - l)}
def carries(X, P, need, budget=200000):
    """need[j] = number of ports of band j that later columns use.  Returns the bands or None."""
    n = len(X[0]); maps = {}; cnt = [0]
    lim = {r: X[0][r - 1][3] for r in range(1, n + 1) if X[1][r - 1] == 3 and len(X[0][r - 1]) == 6 and X[0][r - 1][:3] == (0, 1, 2)}
    def mp(r):
        if r not in maps: maps[r] = smap(X, r)
        return maps[r]
    top = [max([len(P[j])] + [k + 1 for x in P for k, c in enumerate(x) if c == j]) for j in range(len(P))]
    # columns are placed from the last to the first; a band is fixed by its ports, its free points are filled from the maps of later columns
    def place(j, fixed):            # fixed: dict (column, i) -> point
        cnt[0] += 1
        if cnt[0] > budget: return None
        if j < 0:
            seq = [fixed.get((c, i)) for c in range(len(P)) for i in range(top[c] + 1) if (c, i) in fixed]
            return fixed if all(a < b for a, b in zip(seq, seq[1:])) else None
        col = P[j]; h = len(col)
        if h == 0: return place(j - 1, fixed)
        hi = min([v for (c, i), v in fixed.items() if c > j], default=n + 1)
        rs = [fixed[(j, h)]] if (j, h) in fixed else range(n, 2, -1)
        for r in rs:
            if r >= hi: continue
            def ports(k, fx):       # assign ports h, h-1, ..., 1
                cnt[0] += 1
                if cnt[0] > budget: return None
                if k == 0: return place(j - 1, fx)
                c = col[k - 1]
                cand = [fx[(j, k)]] if (j, k) in fx else [r] if k == h else range(fx[(j, k + 1)] - 1, 2, -1)
                for q in cand:
                    if q > n: continue
                    if k == 1:
                        if q not in lim: continue
                        new = [((j, 1), q), ((c, 0), lim[q])]
                        opts = [new]
                    else:
                        m = sorted(mp(q).items())
                        if not m or m[-1][1] != q or len(m) < k + 1: continue
                        opts = [[y for i, (u, v) in enumerate(m[-k - 1:]) for y in (((c, i), u), ((j, i), v))]] if len(m) == k + 1 else \
                               [[y for i, t in enumerate(sel) for y in (((c, i), m[t][0]), ((j, i), m[t][1]))] for sel in sels(len(m), k + 1)]
                    for o in opts:
                        g = dict(fx); good = True
                        for key, v in o:
                            if g.setdefault(key, v) != v: good = False; break
                        if good:
                            a = ports(k - 1, g)
                            if a: return a
                return None
            a = ports(h, fixed)
            if a: return a
        return None
    return place(len(P) - 1, {})
import itertools
def sels(n, k):                     # choose k pairs, the last one always taken
    for s in itertools.islice(itertools.combinations(range(n - 1), k - 1), 400): yield s + (n - 1,)
def seed(K): return [[], [0] * K]
def three(K): return [[], [0] * K, [1] * K]
def four(K): return [[], [0] * K, [1] * K, [2] * K]
if __name__ == '__main__':
    for m in (2, 4, 6, 8):
        X = start(m); best = {}; t0 = time.time(); i = 0
        while X and len(X[0]) < 400 and time.time() - t0 < 12:
            for nm, f in (('seed', seed), ('three', three), ('four', four)):
                K = best.get(nm, (0,))[0] + 1
                while carries(X, f(K), None, 20000): best[nm] = (K, i, len(X[0])); K += 1
            X = call(X, 1); i += 1
        print('start', m, 'calls', i, 'largest K with (call, rows):', best, flush=True)
