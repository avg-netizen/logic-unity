#!/usr/bin/env python3
"""tables.py parse | compare | script SEED: counts for the parser, the comparison with tidying, and the scripts, against the bounds of the note"""
import sys, random
from sizes import X, lenR, src, esz, ssize, dag, nl
T, F, node, up, dn, rel, unr, monus, slot, Bl, Lr, R = (getattr(X, n) for n in 'T F node up dn rel unr monus slot Bl Lr R'.split())
class Run:
    """the parser of text.py with a table for D; for every entry also the number of calls of D and St that the recursion without a table would make"""
    def __init__(s, U): s.memo = {}; s.look = s.st = 0; s.twice = 0; s.P0 = U[3:]
    def D(s, m, k, P):
        s.look += 1; key = (m, k, P)
        if key not in s.memo: s.memo[key] = s.raw(m, k, P)
        return s.memo[key]
    def raw(s, m, k, P):
        if P == F: return 's', 1
        if m == 0 or P[:5] != F or len(P) < len(T(k, 5)) + 19: return None, 1
        c = 1
        for i in range(len(P)):
            P1 = P[:i]; j = slot(P1); j1 = j + len(T(k, j)); B = Bl(P1, j, j1); H = P1 + T(k, j) + B; de = monus(j1, 4) + len(B)
            if P[:len(H)] != H: continue
            p, n1 = s.D(m - 1, k, P1); c += n1
            if p is None: continue
            Z = P[len(H):]
            for n in range(len(Z) + 1):
                Y = Z[:n]; Y1 = unr(de, Y)
                if rel(monus(j1, 3), de, Y1) != Y: continue
                q, n1 = s.D(m - 1, k, Y1); c += n1
                if q is None: continue
                ev, n1 = s.stream(m - 1, k, p, q, Z[n:]); c += n1
                if ev is not None: return X.pack(p, q, ev), c
        t, n1 = s.D(m - 1, k + 1, P); c += n1
        return (None if t is None else ('r', t)), c
    def stream(s, m1, k, p, q, V0):
        Ps, Qs = R(k, p), R(k, q); o = slot(Ps + Lr(k, Ps, Qs, slot(Ps))); L = Lr(k, Ps, Qs, o); lam = len(L); c = [0]; hist = {}
        def St(xs, V):
            s.st += 1; c[0] += 1; W = sum(xs)
            if hist.setdefault(W, xs) != xs or c[0] > len(V0) + 1: s.twice += 1
            if not V: return ()
            def choices():
                for l in range(len(xs)):
                    if V[0] == node(o + sum(xs[:l]), o + W): yield ('link', l), 1
                if V[:lam] == up(o, W, L):
                    for n in range(monus(len(V), lam) + 1):
                        Y = V[lam:lam + n]; Y1 = unr(monus(o, 4) + lam, dn(o, W, Y))
                        if up(o, W, rel(monus(o, 3), monus(o, 4) + lam, Y1)) == Y:
                            e, n1 = s.D(m1, k, Y1); c[0] += 0; plain[0] += n1
                            if e is not None: yield ('kid', e), lam + n
            for e, d in choices():
                r = St(xs + (d,), V[d:])
                if r is not None: return (e,) + r
            return None
        plain = [0]; r = St((), V0); return r, c[0] + plain[0]
s = 's'; m = lambda p, q, K=(), w=(): ('m', p, q, tuple(K), tuple(w))
def fams(N):
    a = b = c = s; f = {k: [] for k in 'left right kid raise links kids both exp'.split()}; g = s
    for i in range(1, N + 1):
        a = m(a, s); b = m(s, b); c = m(s, s, [c], [0]); z = m(s, s)
        if i < 4: g = m(s, s, [g, g], [0, 1])
        for _ in range(i): z = ('r', z)
        f['left'].append(a); f['right'].append(b); f['kid'].append(c); f['raise'].append(z)
        f['links'].append(m(s, s, [s], [0] + [1] * i)); f['kids'].append(m(s, s, [s] * i, range(i)))
        if i < 4: f['both'].append(g)
        f['exp'].append(m(s, s, [s], list(range(i + 2)) + list(range(i + 1, 1, -1))))
    return f
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'parse':
        print('family i | rows l | calls of D with table: look-ups, entries | St with table | without a table: calls of D and St | position reached twice | largest label - l')
        for name, ps in fams(int(sys.argv[2])).items():
            for i, p in enumerate(ps, 1):
                l = lenR(0, p)
                if l > 330: continue
                U = X.STEM + R(0, p); r = Run(U); z, n = r.D(monus(l, 20), 0, U[3:])
                assert R(0, z) == U[3:]
                print(name, i, '|', l, '|', r.look, len(r.memo), '|', r.st, '|', n, '|', r.twice, '|', max(x for row in U for x in row[0]) - l, max(len(row[0]) for row in U), flush=True)
    if mode == 'compare':
        import canon
        cnt = [0]
        def cmpc(u, v):              # comparison without a table, calls of the functions on expressions and on sums counted as in RoadMixedCostCompare
            cnt[0] += 1
            if u == 's' or v == 's': return (u != 's') - (v != 's')
            if u[0] < v[0]: return s1(u, v)
            if u[0] > v[0]: return -s1(v, u)
            r = cmpc(u[1], v[1])
            if r: return s2(u, v) if r < 0 else -s2(v, u)
            r = cmpc(u[2], v[2])
            if r: return s3(u[3], v) if r < 0 else -s3(v[3], u)
            return sc(u[3], v[3])
        def s1(u, x): return s2(u, x) if cmpc(u[1], x) < 0 else 1
        def s2(u, x):
            r = cmpc(u[2], x); return 1 if r > 0 else s3(u[3], x) if r < 0 else 0 if not u[3] else 1
        def s3(c, x):
            cnt[0] += 1
            if not c or c[0][0] is None: return -1
            r = cmpc(c[0][0], x); return r if r else 0 if c == ((c[0][0], None),) else 1
        def sc(c, d):
            cnt[0] += 1
            if not c or not d: return bool(c) - bool(d)
            (o, e), (o1, f) = c[0], d[0]
            r = (X.ncmp(e, f) if o is None and o1 is None else -1 if o is None else 1) if o is None or o1 is None else cmpc(o, o1) or X.ncmp(e, f)
            return r or sc(c[1:], d[1:])
        def wt(u): return 1 if u == 's' else 1 + wt(u[1]) + wt(u[2]) + sum(1 + (0 if o is None else wt(o)) for o, _ in u[3])
        r = random.Random(int(sys.argv[2])); worst = 0; bad = wrong = 0; best = None
        for t in range(20000):
            p = canon.rnd(r.randrange(2, 30)); u = X.at(p, 0); v = X.at(canon.rnd(r.randrange(2, 30)) if r.random() < .5 else p, 0)
            cnt[0] = 0; wrong += cmpc(u, v) != X.cmp(u, v); q = cnt[0] / (wt(u) * wt(v)); bad += cnt[0] > 2 * wt(u) * wt(v)
            if wt(u) > 3 and wt(v) > 3 and q > worst: worst = q; best = (cnt[0], wt(u), wt(v))
        print('pairs 20000, different answers', wrong, ', calls above 2|u||v|', bad, ', largest quotient calls/(|u||v|) for |u|,|v| > 3:', best)
        for name in ('left', 'right', 'kid', 'both'):
            row = []
            for p in fams(10)[name]:
                u = X.at(p, 0); cnt[0] = 0; cmpc(u, u); row.append((wt(u), cnt[0]))
            print('  u with itself,', name, '(|u|, calls):', row)
    if mode == 'script':
        r = random.Random(int(sys.argv[2])); badv = bads = bada = 0; mx = 0
        def ac(s): return 1 if s is None or s[0] == 'say' else 1 + ac(s[1]) + (ac(s[2]) if s[0] == 'seq' else 0)
        for t in range(4000):
            n = r.randrange(1, 13); w = [r.randrange(1 + j) for j in range(n)]; s_ = X.read(1, w); q = set(); dag(s_, q)
            bada += ac(s_) > 2 * n + 1; bads += len(q) > 3 * n * n + n + 1; badv += any(nl(X.cnf(z)) > n for z in q); mx = max(mx, len(q) / n)
        print('words 4000: nodes outside exponents > 2n+1:', bada, '; different parts > 3n^2+n+1:', bads, '; part with a value longer than n:', badv, '; largest parts/n', round(mx, 2))
        for i in range(1, 9):
            w = list(range(i + 2)) + list(range(i + 1, 1, -1)); z = X.read(1, w); q = set(); dag(z, q)
            print('  W', i, 'letters', len(w), 'tree', ssize(z), '2^(m+3)-5 =', 2 ** (i + 3) - 5, 'different parts', len(q), 'value', nl(X.cnf(z)))
