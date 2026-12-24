"""Test of steps 2 and 3 for one mover along longer index orders (NOTE.md). A seed is (c, k, n) = w^2*c + w*k + n; 'none' is (-1, 0, 0).
A point is a dict (seed, exponent) -> multiplicity. The shrunk copy has its seeds in an initial segment w*k + m."""
import random, sys
NONE = (-1, 0, 0)
def head(x): return max(x) if x else None
def add(x, y):
    if not y: return dict(x)
    h = head(y); z = {c: m for c, m in x.items() if c > h}; z.update(y); z[h] = y[h] + x.get(h, 0); return z
def wit(x, y):
    for c in sorted(set(x) | set(y), reverse=True):
        if x.get(c, 0) != y.get(c, 0): return c
def lt(x, y):
    c = wit(x, y); return c is not None and x.get(c, 0) < y.get(c, 0)
def mul(x):
    if not x: return {}
    s, l = head(x); return {(s, l + 1): 1}
def mv(f, x): return {((s if s == NONE else f(s)), l): m for (s, l), m in x.items()}
def facts(P, f):
    n = range(len(P)); F = [lt(P[a], P[b]) for a in n for b in n]
    F += [add(P[a], P[b]) == P[c] for a in n for b in n for c in n]
    F += [mv(f, P[a]) == P[b] for a in n for b in n] + [mul(P[a]) == P[b] for a in n for b in n]
    F += [(sum(p.values()) == 1, p == {(NONE, 0): 1}, (not p) or (sum(p.values()) == 1 and head(p)[1] == 0)) for p in P]
    return F
def rnd_sigma(rg):
    """on each block w^2*c one of: identity; w*k+n -> w*k+n+d; -> w*(k+d)+n; the identity below w*k0+n0 and then one of these"""
    par = [(rg.choice('inkNK'), rg.randrange(1, 3), rg.randrange(0, 3), rg.randrange(0, 4)) for _ in range(3)]
    def f(s):
        c, k, n = s; t, d, k0, n0 = par[c]
        if t == 'i': return s
        if t in 'NK' and (k, n) < (k0, n0): return s
        return (c, k, n + d) if t in 'nN' else (c, k + d, n)
    def inv(s):
        c, k, n = s; t, d, k0, n0 = par[c]
        for u in ((s,) + (((c, k, n - d),) if n >= d else ()) + (((c, k - d, n),) if k >= d else ())):
            if f(u) == u != s: continue
            if f(u) == s: return u
        return None
    return f, inv
def iterate(f, s, k):
    for _ in range(k): s = f(s)
    return s
def shrink(P, f, inv, stat):
    n = len(P)
    Q = list(P) + [add(a, b) for a in P for b in P] + [mv(f, p) for p in P] + [mul(p) for p in P]; N = len(Q)
    sp = {head(x) for x in Q if x} | {wit(x, y) for x in Q for y in Q if x != y} | {sorted(x)[-2] for x in Q if len(x) > 1}
    def orb(s):
        while s != NONE:
            t = inv(s)
            if t is None or t == s: break
            s = t
        return s
    keep = {(orb(s), l) for s, l in sp}
    Q1 = [{c: m for c, m in x.items() if (orb(c[0]), c[1]) in keep} for x in Q]
    starts = sorted({o for o, l in keep if o != NONE}); exps = {l for o, l in keep if o != NONE}
    classes = []
    for o in starts:
        if classes and f(o) != o and f(classes[-1][0]) != classes[-1][0] and iterate(f, classes[-1][0], 80) >= o: classes[-1].append(o)
        else: classes.append([o])
    movs = [(i, n + n * n + i) for i in range(n)] + [(i, j) for i in range(n) for j in range(n) if mv(f, P[i]) == P[j]]
    R = [{c: m for c, m in x.items() if c[0] == NONE} for x in Q1[:n]]
    sig = {}; a = b = 0                      # the next new seed is w*a + b
    for st in classes:
        if f(st[0]) == st[0]:
            new = (0, a, b); b += 1; sig[new] = new
            for l in exps:
                for i in range(n):
                    if Q1[i].get((st[0], l)): R[i][new, l] = Q1[i][st[0], l]
            continue
        lo, hi = st[0], iterate(f, st[0], 80)
        ch = [max((c for c in x if lo <= c[0] < hi), default=None) for x in Q1]      # the highest letters inside the class: special too
        spc = {c[0] for c in sp if lo <= c[0] < hi} | {c[0] for c in ch if c}
        top = max(spc | set(st)); bounds = [lo]
        while bounds[-1] <= top: bounds.append(f(bounds[-1]))
        K = len(bounds) - 1; at = {}; dom = {}
        for o in st:
            s = o
            while s < bounds[-1]:
                k = max(k for k in range(K) if bounds[k] <= s); at[k, o] = s; dom[s] = k; s = f(s)
        busy = sorted({dom[o] for o in st} | {dom[s] for s in spc}); assert busy[0] == 0 and busy[-1] == K - 1
        far = {o: at[K - 1, o] for o in st}
        def vec(k, o, l): return tuple(x.get((at[k, o], l), 0) for x in Q1)
        def itype(s):
            Z = [i for i in range(N) if not Q[i] or head(Q[i])[0] < s or ch[i] is None or ch[i][0] < s]; E = []
            for p in range(n):
                for c in range(n): E.append((n + p * n + c, p if not P[c] or head(P[c])[0] < s else c))
            E += [(i, j) for i in range(N) for j in range(i) if Q[i] == Q[j] or wit(Q[i], Q[j])[0] < s]
            return Z, E
        D = []
        for i, k in enumerate(busy):
            if i and k > busy[i - 1] + 1:
                run = range(busy[i - 1] + 1, k); q = len(run); k0 = run[0] - 1; os_ = [o for o in st if (k0, o) in at]
                Z, E = itype(at[run[0], os_[0]])
                for o in os_:
                    for u in run: assert itype(at[u, o]) == (Z, E)
                for q2 in range(1, q + 1):
                    ok, got = True, {}
                    for o in os_:
                        for l in exps:
                            par = {}
                            def fd(u):
                                while par.setdefault(u, u) != u: u = par[u]
                                return u
                            for t in range(1, q2 + 1):
                                for z in Z: par[fd((t, z))] = fd('zero')
                                for i1, j1 in E: par[fd((t, i1))] = fd((t, j1))
                            for t in range(q2 + 1):
                                for i1, j1 in movs: par[fd((t, i1))] = fd((t + 1, j1))
                            val = {fd('zero'): 0}
                            for t, v in ((0, vec(k0, o, l)), (q2 + 1, vec(k, o, l))):
                                for i1 in range(N):
                                    if val.setdefault(fd((t, i1)), v[i1]) != v[i1]: ok = False
                            if not ok: break
                            got[o, l] = [tuple(val.get(fd((t, i1)), 0) for i1 in range(N)) for t in range(1, q2 + 1)]
                        if not ok: break
                    if ok: break
                assert ok
                stat['run'] = max(stat['run'], q); stat['short'] = max(stat['short'], q2); stat['cut'] += q - q2
                D += [[(o, {l: got[o, l][t] for l in exps}) for o in os_] for t in range(q2)]
            D.append([(o, {l: vec(k, o, l) for l in exps}) for o in st if (k, o) in at])
        num = {}
        for k, dd in enumerate(D):
            for o, vs in sorted(dd, key=lambda t: far[t[0]]):
                num[k, o] = (0, a, b); b += 1
                for l, v in vs.items():
                    for i in range(n):
                        if v[i]: R[i][num[k, o], l] = v[i]
        for (k, o), s in num.items():
            sig[s] = num[k + 1, o] if (k + 1, o) in num else (0, a, s[2] + len(st))
        a += 1; b = 0
        stat['moved'] = max(stat['moved'], a)
    ks = sorted(sig); assert all(sig[ks[i]] < sig[ks[i + 1]] for i in range(len(ks) - 1))
    stat['type'] = max(stat['type'], (a, b))
    return R, (lambda s: sig[s])
def rnd_copy(rg):
    f, inv = rnd_sigma(rg); P = []
    def letter(): return ((NONE if rg.random() < .1 else (rg.randrange(3), rg.randrange(4), rg.randrange(5))), rg.randrange(2))
    for _ in range(rg.randrange(1, 3)): P.append({letter(): rg.randrange(1, 4) for _ in range(rg.randrange(1, 4))})
    for _ in range(rg.randrange(1, 3)):                   # orbit sums, also inside sums with letters of higher classes
        u = rg.choice(P); a = min(u)[0]
        if a == NONE or f(a) == a: continue
        t = {c: m for c, m in u.items() if a <= c[0] < f(a)}; w, v = {}, t
        for _ in range(rg.randrange(1, 14)): w = add(v, w); v = mv(f, v)
        P += [w, v, add(rg.choice(P), w)]
        if rg.random() < .6: P.append(add(v, w))
    while len(P) < 6:
        x, y = rg.choice(P), rg.choice(P); P.append(rg.choice([add(x, y), mv(f, x), mul(x), mv(f, mv(f, x))]))
    rg.shuffle(P); return P[:7], f, inv
if __name__ == '__main__':
    T = int(sys.argv[1]); rg = random.Random(int(sys.argv[2])); stat = dict(run=0, short=0, cut=0, moved=0, type=(0, 0)); bad = up = multi = 0
    for t in range(T):
        P, f, inv = rnd_copy(rg); R, g = shrink(P, f, inv, stat)
        G = lambda s: g(s)
        if facts(P, f) != facts(R, G):
            bad += 1
            if bad < 3: print('BAD', P, R)
        up += any(lt(p, r) for p, r in zip(P, R))
    print('copies', T, 'facts changed', bad, 'some point went up', up, stat)
