#!/usr/bin/env python3
"""lemmas.py: random tests of the statements in sections 7 to 12 of finite-paper/PROOF.md, with the program text.py. Prints for each statement: cases in which the hypothesis held, failures."""
import sys, random; sys.argv = ['lemmas.py', 'none']
from text import *
r = random.Random(20261224); C = {}
def T_(name, hyp, concl):
    c = C.setdefault(name, [0, 0])
    if hyp: c[0] += 1; c[1] += not concl()
def note(n):
    if n == 0 or r.random() < .3: return None
    return add(add(ins(note(n-1), r.randint(1, 2), None), note(n-1)), note(n-1))
def expr(n):
    if n <= 0 or r.random() < .25: return 's'
    return (r.randint(0, 2), expr(n-1), expr(n-1), summ(n-1))
def term(n): return (None if r.random() < .15 else expr(n), note(1) if r.random() < .5 else None)
def summ(n, srt=True):
    x = [term(n) for _ in range(r.choice([0, 0, 1, 1, 2, 3]))]
    return tuple(sorted(x, key=functools.cmp_to_key(tcmp), reverse=True)) if srt else tuple(x)
def script(n, letters):
    c = r.random()
    if n == 0 or c < .1: return ('say', r.choice(letters)) if r.random() < .8 else None
    if c < .3: return ('say', r.choice(letters))
    return ('seq' if c < .65 else 'loop', script(n-1, letters), script(n-1, letters if c < .65 else [0, 1, 2, 3]))
def tree(n):
    if n == 0 or r.random() < .25: return a[r.randrange(4)]
    return ('b', r.randrange(4), tree(n-1), tree(n-1), tree(n-1))
lv = lambda x: x in (a[1], a[2]) if x[0] == 'a' else [lambda: lv(x[2]) or lv(x[3]), lambda: lv(x[2]), lambda: True, lambda: lv(x[4])][x[1]]()
def Ex(x): return x in (a[0], a[1]) or x[0] == 'b' and x[1] in (0, 1) and x[4] == a[0] and Ex(x[2]) and Ex(x[3]) and (x[1] == 0 or lv(x[2]))
def Src(x): return x == a[2] or x[0] == 'b' and (x[1] == 2 and Src(x[2]) and Src(x[3]) and Am(x[4]) or x[1] == 3 and x[2] == x[3] == a[0] and Src(x[4]))
def Am(x): return Src(x) or x in (a[0], a[1]) or x[0] == 'b' and x[4] == a[0] and (x[1] == 0 and Am(x[2]) and Am(x[3]) or x[1] == 1 and Am(x[2]) and Ex(x[3]) and lv(x[2]))
def od(x):
    if x == a[1]: return ONE
    return (add if x[1] == 0 else mul)(od(x[2]), od(x[3])) if x[0] == 'b' and x[1] < 2 else None
def val(n, x):
    if x[0] == 'a': return [(), ((None, None),), (('s', None),), ()][x[1]]
    j, x1, x2, x3 = x[1:]
    return oplus(val(n, x1), val(n, x2)) if j == 0 else odot(val(n, x1), od(x2)) if j == 1 else (((n, hd(val(n, x1)), hd(val(n, x2)), val(n, x3)), None),) if j == 2 else val(n + 1, x3)
def gen(kind, n):
    c = r.random()
    if kind == 'E':
        if n == 0 or c < .3: return a[r.randrange(2)]
        x = gen('E', n-1); return ('b', 1 if c > .65 and lv(x) else 0, x, gen('E', n-1), a[0])
    if kind == 'S':
        if n == 0 or c < .25: return a[2]
        return ('b', 3, a[0], a[0], gen('S', n-1)) if c < .5 else ('b', 2, gen('S', n-1), gen('S', n-1), gen('A', n-1))
    if n == 0 or c < .2: return a[r.randrange(3)]
    if c < .5: return gen('S', n)
    x = gen('A', n-1); return ('b', 1, x, gen('E', n-1), a[0]) if c > .75 and lv(x) else ('b', 0, x, gen('A', n-1), a[0])
def sk(s, f=lambda p: p): return None if s is None else ('say', f(s[1])) if s[0] == 'say' else ('seq', sk(s[1], f), sk(s[2], f)) if s[0] == 'seq' else ('loop', sk(s[1], f), ('note', cnf(s[2])))
def app(x, t):
    if t is None: return x
    if t[0] == 'say': return ('seq', x, t)
    if t[0] == 'seq': return app(app(x, t[1]), t[2])
    return ('seq', x, t) if live(t[2]) else app(x, t[1])
def scoped(d, w): return all(p < d + k for k, p in enumerate(w))
def pure(w): return all(p == 0 or 3 <= p < 3 + k for k, p in enumerate(w))
def srt(x): return all(tcmp(x[i], x[i+1]) >= 0 for i in range(len(x) - 1))
def word(d, n): return tuple(r.randrange(d + k) if d + k else 0 for k in range(n)) if d else ()
def shw(d, n, w): return tuple(p + n if p >= d else p for p in w)
def red(u): return u == 's' or (cmp(u, u[2]) != 0 and cmp(u, hd(u[3])) != 0 and red(u[1]) and red(u[2]) and all(o is None or red(o) for o, _ in u[3]))
def prin(i, u): return u == 's' or (i <= u[0] and prin(u[0], u[1]) and prin(u[0], u[2]) and srt(u[3]) and all(o is not None and prin(u[0], o) for o, _ in u[3]))
W = lambda e: (e, 1, None); lead = lambda x: x[0]
for _ in range(int(6000)):
    x, y, z, w = (note(2) for _ in range(4))
    T_('7.1 trans', ncmp(x, y) <= 0 and ncmp(y, z) <= 0, lambda: ncmp(x, z) <= 0); T_('7.1 eq', ncmp(x, y) == 0, lambda: x == y)
    T_('7.2', True, lambda: add(add(x, y), z) == add(x, add(y, z)) and add(x, None) == x)
    T_('7.3 left', ncmp(x, y) <= 0, lambda: ncmp(add(x, z), add(y, z)) <= 0 and ncmp(add(z, x), add(z, y)) <= 0); T_('7.3 strict', y is not None, lambda: ncmp(x, add(x, y)) < 0)
    T_('7.3 (z)', w is not None and (x is None or ncmp(lead(x), w) < 0), lambda: add(x, y) == y or add(x, y) is None or ncmp(lead(add(x, y)), w) < 0)
    T_('7.4 laws', True, lambda: mul(mul(x, y), z) == mul(x, add(y, z)) and mul(ONE, y) == W(y) and ncmp(x, W(x)) < 0 and W(add(x, y)) == mul(W(x), y))
    T_('7.4 mono', ncmp(x, y) <= 0 and ncmp(z, w) <= 0, lambda: ncmp(mul(x, z), mul(y, w)) <= 0); T_('7.4 pw', x is not None, lambda: ncmp(W(y), mul(x, y)) <= 0)
    u, v, t = (expr(2) for _ in range(3)); c, d, e = (summ(2) for _ in range(3)); f = summ(2, False)
    T_('8.1', True, lambda: cmp(u, v) == -cmp(v, u))
    if u != 's':
        T_('8.2', s1(u, v) <= 0, lambda: s2(u, v) == s1(u, v) and s3(u, v) <= 0); T_('8.2 lt', s1(u, v) < 0, lambda: s2(u, v) < 0 and s3(u, v) < 0)
        T_('8.3 gt', s1(u, v) > 0, lambda: cmp(u, v) > 0); T_('8.3 eq', s1(u, v) == 0, lambda: cmp(u, v) >= 0)
        T_('8.4', True, lambda: cmp(u[1], u) < 0 and cmp(u[2], u) <= 0 and (cmp(u[2], u) < 0 or not u[3]) and scmp(u[3], ((u, None),)) <= 0)
        T_('s3 = cmp', True, lambda: s3(u, v) == scmp(u[3], ((v, None),)))
        if v != 's': T_('8.6', u[0] <= v[0] and cmp(u[1], v[1]) <= 0 and cmp(u[2], v[2]) <= 0 and scmp(u[3], v[3]) <= 0, lambda: cmp(u, v) <= 0)
    # scans with the value 'equivalent': q (or the only atom, exponent 0) is equivalent to v, also with v and q different expressions
    v2 = r.choice([v, tidy(v), (v[0], v[1], v, ()) if v != 's' else v])
    for uu in ((r.randint(0, 2), t, v2, ()), (r.randint(0, 2), t, u, ((v2, None),))):
        T_('8.3 eq aimed', s1(uu, v) == 0, lambda: cmp(uu, v) >= 0); T_('D2', s1(uu, v) == 0 and v != 's', lambda: s1(v, uu) <= 0)
    if u != 's' and v != 's': T_('D1', s1(u, v) > 0, lambda: s1(v, u) < 0)
    T_('8.5', cmp(u, v) <= 0 and cmp(v, t) <= 0, lambda: cmp(u, t) <= 0)
    T_('9.1', c, lambda: scmp(c[1:], c) < 0); T_('9.2', True, lambda: srt(oplus(c, d)) and srt(odot(c, x))); T_('9.3', True, lambda: scmp(f, oplus(f, d)) <= 0); T_('9.4', True, lambda: scmp(d, oplus(f, d)) <= 0)
    g = summ(2, False); T_('9.5', scmp(f, g) <= 0 and scmp(c, d) <= 0, lambda: scmp(oplus(f, c), oplus(g, d)) <= 0); T_('9.6', True, lambda: oplus(oplus(f, g), e) == oplus(f, oplus(g, e)) and odot(odot(f, x), y) == odot(f, add(x, y)))
    T_('9.7', scmp(f, g) <= 0 and ncmp(x, y) <= 0, lambda: scmp(odot(f, x), odot(g, y)) <= 0 and scmp(f, odot(f, x)) <= 0)
    p, q = gen('A', 3), gen('A', 3); h = gen('E', 3); n = r.randrange(3)
    pb = lambda x, a_: bool(x) == (a_ is not None) and (not x or x[0][0] is None and ncmp(W(x[0][1]), a_) <= 0)
    T_('10.2 V1', True, lambda: lv(p) == bool(val(n, p))); T_('10.2 V3', True, lambda: Ex(h) and Am(h) and pb(val(n, h), od(h))); T_('10.2 V4', True, lambda: srt(val(n, p)))
    T_('9.9', bool(f), lambda: scmp(val(n, h), odot(f, od(h))) <= 0); T_('10.5', True, lambda: Am(p) and scmp(val(n, p), val(n + 1, p)) <= 0)
    if r.random() < .6 and p[0] == 'b': p1 = r.choice(p[2:])
    else: p1 = gen('A', 1)
    T_('10.7', Am(p1) and emb(p1, p), lambda: scmp(val(n, p1), val(n, p)) <= 0); T_('10.7 b', emb(p, q), lambda: scmp(val(n, p), val(n, q)) <= 0)
    h1 = r.choice([gen('E', 1), h[2] if h[0] == 'b' else h, h[3] if h[0] == 'b' else h]); T_('10.6', emb(h1, h), lambda: ncmp(od(h1), od(h)) <= 0)
    E = tuple(expr(1) for _ in range(r.randint(0, 3))); s, s0 = script(3, [0, 1, 2, 3]), script(2, [0, 1, 2, 3])
    T_('9.8', True, lambda: bool(ssum(E, s)) == live(s) == (cnf(s) is not None))
    i = r.randrange(5); one = script(3, [i])
    T_('12.5(2)', True, lambda: base(process(i, s0, s)) <= base(s0) | base(s) - {i}); T_('12.7', True, lambda: ssum(E, process(i, s0, one)) == odot(ssum(E, s0), cnf(one)) and cnf(process(i, s0, one)) == mul(cnf(s0), cnf(one)))
    T_('12.8(2)', i not in base(s), lambda: process(i, s0, app(one, s)) == app(process(i, s0, one), s)); T_('12.8(1)', i not in base(s), lambda: process(i, s0, s) == app(s0, s))
    T_('12.8(3)', True, lambda: ssum(E, app(s0, s)) == oplus(ssum(E, s0), ssum(E, s)) and cnf(app(s0, s)) == add(cnf(s0), cnf(s)))
    d_ = r.randint(1, 3); w1, z1 = word(d_, r.randint(0, 4)), word(d_, r.randint(0, 4)); w2 = tuple(r.randrange(7) for _ in range(r.randint(0, 4)))
    T_('12.5(3)', True, lambda: all(b < d_ for b in base(read(d_, w1)))); zz = w2 and base(read(d_ + len(w2), w1))
    T_('12.8(4)', bool(w2) and all(b < d_ for b in zz), lambda: read(d_, w2 + w1) == app(read(d_, w2), read(d_ + len(w2), w1)))
    T_('12.9', True, lambda: ssum(E, read(d_, join(d_, w2, z1))) == oplus(ssum(E, read(d_, w2)), ssum(E, read(d_, z1))) and cnf(read(d_, join(d_, w2, z1))) == add(cnf(read(d_, w2)), cnf(read(d_, z1))) and scoped(d_, join(d_, w1, z1)))
    j_ = r.randint(1, 5); ren = lambda p, D_=d_, J_=j_, m_=[r.randrange(j_) for _ in range(9)]: m_[p] if p < D_ else J_ + (p - D_)
    T_('12.6(2)', True, lambda: sk(read(d_, w2), ren) == sk(read(j_, tuple(map(ren, w2)))))
    pu = tuple(r.choice([0] + list(range(3, 3 + k))) for k in range(r.randint(0, 5)))
    T_('12.10(1)', True, lambda: scoped(d_ + 1, tg(d_, pu)) and base(read(d_ + 1, tg(d_, pu))) <= {d_} and cnf(read(d_ + 1, tg(d_, pu))) == cnf(read(3, pu))); T_('12.10(2)', True, lambda: pure((0,) + tg(3, pu)) and cnf(read(3, (0,) + tg(3, pu))) == W(cnf(read(3, pu))))
    pf = pw(y) if ncmp(y, W(W(W(None)))) < 0 else (); T_('12.10(3)', pf or y is None, lambda: pure(pf) and cnf(read(3, pf)) == y)
    so = tuple((o, ex if ncmp(ex, W(W(None))) < 0 else None) for o, ex in c if o is not None); so = tuple(sorted(so, key=functools.cmp_to_key(tcmp), reverse=True)); k = r.randint(0, 2); EE = tuple(expr(1) for _ in range(k)) + tuple(o for o, _ in so) + tuple(expr(1) for _ in range(r.randint(0, 1)))
    T_('12.11', bool(so), lambda: scoped(len(EE), digits(len(EE), k, so)) and ssum(EE, read(len(EE), digits(len(EE), k, so))) == so)
    T_('12.1', True, lambda: cmp(tidy(u), u) == 0 and scmp(tidys(c), c) == 0); T_('12.2', True, lambda: red(tidy(u))); T_('12.3', cmp(u, v) == 0, lambda: tidy(u) == tidy(v)); T_('12.3 red', cmp(u, v) == 0 and red(u) and red(v), lambda: u == v)
    T_('12.4', prin(0, u), lambda: prin(0, tidy(u)) and at(real(0, u), 0) == u)
bad = 0
for k, (n, f) in C.items(): bad += f; print(f'{k:12} cases {n:6} failures {f}')
print('statements', len(C), 'failures', bad)
