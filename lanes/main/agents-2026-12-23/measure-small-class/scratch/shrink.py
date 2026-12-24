"""Test of the two steps of the proof for one mover (NOTE.md, section 3): deletion of idle orbits, and shortening of quiet runs.
A point is a dict letter -> multiplicity; a letter is (seed, exponent), seed -1 for 'none'. Random copies are made, all signed facts are read off,
the copy is shrunk, and the facts are read off again with the new mover."""
import random, sys
from itertools import product
def head(x): return max(x) if x else None
def add(x, y):
    if not y: return dict(x)
    h = head(y); z = {c: m for c, m in x.items() if c > h}
    for c, m in y.items(): z[c] = m
    z[h] = y[h] + x.get(h, 0)
    return z
def key(x): return sorted(((c, m) for c, m in x.items()), reverse=True)
def lt(x, y):
    for c in sorted(set(x) | set(y), reverse=True):
        a, b = x.get(c, 0), y.get(c, 0)
        if a != b: return a < b
    return False
def mul(x):
    if not x: return {}
    s, l = head(x); return {(s, l + 1): 1}
def mk(sig):            # sig: list of values on an initial segment, continued with the last shift
    n = len(sig); d = sig[-1] - (n - 1)
    return lambda s: s if s < 0 else (sig[s] if s < n else s + d)
def mv(f, x): return {(f(s), l): m for (s, l), m in x.items()}
def facts(P, f):
    n = range(len(P)); F = []
    S = {(a, b): add(P[a], P[b]) for a in n for b in n}
    F += [lt(P[a], P[b]) for a in n for b in n]
    F += [S[a, b] == P[c] for a in n for b in n for c in n]
    F += [mv(f, P[a]) == P[b] for a in n for b in n]
    F += [mul(P[a]) == P[b] for a in n for b in n]
    F += [(sum(p.values()) == 1, p == {(-1, 0): 1}, (not p) or (len(p) == 1 and sum(p.values()) == 1 and head(p)[1] == 0)) for p in P]
    return F
def wit(x, y):
    for c in sorted(set(x) | set(y), reverse=True):
        if x.get(c, 0) != y.get(c, 0): return c
def shrink(P, f, stat):
    n = len(P)
    Q = list(P) + [add(a, b) for a in P for b in P] + [mv(f, p) for p in P] + [mul(p) for p in P]
    sp = {head(x) for x in Q if x} | {wit(x, y) for x in Q for y in Q if x != y}
    for x in Q:                       # a second letter, for 'not indecomposable'
        if len(x) > 1: sp.add(sorted(x)[-2])
    top = max([s for s, l in sp] + [0])
    LIM = f(f(top)) + 3
    inv = {f(s): s for s in range(LIM)}
    def orb(s):
        while s in inv and inv[s] != s: s = inv[s]
        return s
    def lo(c): return (orb(c[0]) if c[0] >= 0 else -1, c[1])
    keep = {lo(c) for c in sp}
    Q1 = [{c: m for c, m in x.items() if lo(c) in keep} for x in Q]
    seeds = {o for o, l in keep if o >= 0}
    fix = sorted(s for s in seeds if f(s) == s); st = sorted(s for s in seeds if f(s) != s)
    # labels: a kept seed is (domain, orbit)
    dom, pos = {}, {}
    if st:
        a = st[0]; bounds = [a]
        while bounds[-1] <= top: bounds.append(f(bounds[-1]))
        bounds.append(f(bounds[-1]))
        K = len(bounds) - 1
        for o in st:
            s = o
            while s < bounds[-1]:
                dom[s] = max(k for k in range(K) if bounds[k] <= s); pos[s] = o; s = f(s)
        busy = {dom[o] for o in st} | {dom[s] for s, l in sp if s in dom} | {K - 1}
    else: K, busy = 0, set()
    exps = {l for o, l in keep if o >= 0}
    # the domains in order; quiet runs are shortened
    new_doms = []; vals = {}      # vals[(newdomain, orbit, l)] = vector
    at = {(dom[s], pos[s]): s for s in dom}
    def vec(k, o, l): return tuple(x.get((at[k, o], l), 0) for x in Q1)
    movs = [(i, n + n * n + i) for i in range(n)] + [(i, j) for i in range(n) for j in range(n) if mv(f, P[i]) == P[j]]
    b = sorted(busy); order = []
    for i, k in enumerate(b):
        order.append([k])
        if i + 1 < len(b) and b[i + 1] > k + 1: order.append(list(range(k + 1, b[i + 1])))
    N = len(Q); domlist = []
    def itype(s):                 # equalities that hold in the interval of the seed s: from the heads
        E = []
        Z = [i for i, x in enumerate(Q) if not x or head(x)[0] < s]
        for a in range(n):
            for c in range(n):
                y = P[c]; w = n + a * n + c
                if not y or head(y)[0] < s: E.append((w, a))
                else: E.append((w, c))
        for i in range(N):
            for j in range(i):
                if Q[i] == Q[j] or wit(Q[i], Q[j])[0] < s: E.append((i, j))
        return Z, E
    for run in order:
        if len(run) == 1 and run[0] in busy:
            k = run[0]; domlist.append([(o, {l: vec(k, o, l) for l in exps}) for o in st if (k, o) in at]); continue
        q = len(run); k0, k1 = run[0] - 1, run[-1] + 1
        os_ = [o for o in st if (k0, o) in at]
        Z, E = itype(at[run[0], os_[0]])
        for o in os_:             # check: the interval type is the same in the whole run
            for k in run: assert itype(at[k, o]) == (Z, E)
        for q2 in range(1, q + 1):
            ok = True; got = {}
            for o in os_:
                for l in exps:
                    par = {}
                    def fd(u):
                        while par.setdefault(u, u) != u: u = par[u]
                        return u
                    def un(u, v): par[fd(u)] = fd(v)
                    for t in range(1, q2 + 1):
                        for z in Z: un((t, z), 'zero')
                        for i, j in E: un((t, i), (t, j))
                    for t in range(q2 + 1):
                        for i, j in movs: un((t, i), (t + 1, j))
                    v0, v1 = vec(k0, o, l), vec(k1, o, l); val = {fd('zero'): 0}
                    for t, v in ((0, v0), (q2 + 1, v1)):
                        for i in range(N):
                            r = fd((t, i))
                            if val.setdefault(r, v[i]) != v[i]: ok = False
                    if not ok: break
                    got[o, l] = [tuple(val.get(fd((t, i)), 0) for i in range(N)) for t in range(1, q2 + 1)]
                if not ok: break
            if ok: break
        assert ok
        stat['run'] = max(stat['run'], q); stat['short'] = max(stat['short'], q2); stat['cut'] += q - q2
        for t in range(q2): domlist.append([(o, {l: got[o, l][t] for l in exps}) for o in os_])
    # sorting inside a domain: as in the old copy (the order of the images of the starts)
    R = [dict() for _ in range(n)]
    for i in range(n):
        for (s, l), m in Q1[i].items():
            if s < 0: R[i][s, l] = m
            elif s in fix: R[i][fix.index(s), l] = m
    cnt = len(fix); idx = []
    labs = []
    seen_order = {}
    for k, D in enumerate(domlist):
        labs.append(D)
    # order of orbits in a domain: compare far images
    far = {o: at[K - 1, o] for o in st} if st else {}
    num = {}
    for k, D in enumerate(labs):
        for o, vs in sorted(D, key=lambda t: far[t[0]]):
            num[k, o] = cnt
            for l, v in vs.items():
                for i in range(n):
                    if v[i]: R[i][cnt, l] = v[i]
            cnt += 1
    sig = list(range(len(fix)))
    if st:
        for (k, o), s in sorted(num.items(), key=lambda t: t[1]):
            if (k + 1, o) in num: sig.append(num[k + 1, o])
    g = mk(sig) if sig else (lambda s: s)
    assert all(sig[i] < sig[i + 1] for i in range(len(sig) - 1))
    stat['seeds'] = max(stat['seeds'], cnt)
    return R, g
def leq(x, y): return not lt(y, x)
def rnd_copy(rg):
    fx = rg.randrange(0, 3); m = rg.randrange(1, 6); sig = list(range(fx)); s = fx + rg.randrange(0, 4)
    for _ in range(m): sig.append(s); s += rg.randrange(1, 3)
    if rg.random() < .1: sig = list(range(m))
    f = mk(sig); P = []
    def letter(): return (rg.randrange(-1, 9), rg.randrange(0, 2))
    for _ in range(rg.randrange(1, 3)): P.append({letter(): rg.randrange(1, 4) for _ in range(rg.randrange(1, 4))})
    if rg.random() < .8:                 # an orbit word: q blocks, each the image of the one before
        u = P[0]; a = min(s for s, l in u); t = {c: m for c, m in u.items() if a >= 0 and c[0] < f(a)}
        if t and f(a) > a:
            w, v = {}, t
            for _ in range(rg.randrange(1, 14)): w = add(v, w); v = mv(f, v)
            P += [t, w, v, add(v, w)] + ([mv(f, w)] if rg.random() < .7 else [])
    while len(P) < 6:
        x, y = rg.choice(P), rg.choice(P); P.append(rg.choice([add(x, y), mv(f, x), mul(x), mv(f, mv(f, x))]))
    return P[:7], f
if __name__ == '__main__':
    T = int(sys.argv[1]); rg = random.Random(int(sys.argv[2])); stat = dict(run=0, short=0, cut=0, seeds=0); bad = low = same = 0
    for t in range(T):
        P, f = rnd_copy(rg); R, g = shrink(P, f, stat)
        if facts(P, f) != facts(R, g): bad += 1; print('BAD', P, R) if bad < 3 else None
        if not all(leq(a, b) for a, b in zip(R, P)): low += 1
        same += R == P
    print('copies', T, 'facts changed', bad, 'not below', low, 'unchanged', same, stat)
