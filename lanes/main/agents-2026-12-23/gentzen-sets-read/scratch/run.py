import random, sys, collections
import own as O
from own import *
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
O.MODE |= set(sys.argv[3].split(',')) if len(sys.argv) > 3 and sys.argv[3] else set()
NT = int(sys.argv[2]) if len(sys.argv) > 2 else 300
NV = [('fv', i) for i in range(3)]; SV = [('FV', i) for i in range(3)]     # the same numbers for both sorts
cnt = collections.Counter(); LIM = 4000

# ---------- random syntax (lc: k number binders, K set binders passed)
def tm(k, d=2):
    c = R.random()
    if d == 0 or c < .6:
        o = [nm(R.randrange(3)), R.choice(NV)] + [('bv', i) for i in range(k)] * 2
        return R.choice(o)
    if c < .8: return ('S', tm(k, d - 1))
    return (R.choice('+*'), tm(k, d - 1), tm(k, d - 1))
def st(k, K, d):
    if d <= 0 or R.random() < .5: return R.choice(SV + [('BV', i) for i in range(K)] * 3)
    return ('set', fm(k + 1, K, d - 1, False))
def fm(k, K, d, Q=True):
    c = R.random()
    if d <= 0 or c < .15:
        return (R.choice(['eq', 'ne']), tm(k), tm(k)) if R.random() < .35 else (R.choice(['in', 'ni']), tm(k), st(k, K, d))
    if c < .4: return (R.choice(['and', 'or']), fm(k, K, d - 1, Q), fm(k, K, d - 1, Q))
    if c < .6: return (R.choice(['all', 'ex']), fm(k + 1, K, d - 1, Q))
    if c < .8 and Q: return (R.choice(['ALL', 'EX']), fm(k, K + 1, d - 1, Q))
    return (R.choice(['in', 'ni']), tm(k), st(k, K, d))
def newv(s, G):
    u = set().union(*[fvs(X) for X in G]) if G else set()
    c = [(s, i) for i in range(12) if (s, i) not in u]
    return R.choice(c[:2])
# ---------- derived rules
def ident(C):
    """C, not C"""
    c = C[0]
    if c in ('eq', 'ne'): return D('ax', [C, ng(C)])
    if not (cj(C)): return ident(ng(C))
    N = ng(C)
    if c == 'in':
        if C[2][0] == 'FV' or R.random() < .3: q = ('eq', C[1], C[1]); return D('cut', q, D('ax', [q]), D('axS', (C[1], C[1], C[2])))
        return D('set', C, D('set', N, ident(insn(C[1], C[2][1]))))
    if c == 'and': return D('and', C, D('or', (0, N), ident(C[1])), D('or', (1, N), ident(C[2])))
    if c == 'all': v = newv('fv', [C]); return D('all', (C, v), D('ex', (N, v), ident(insn(v, C[1]))))
    v = newv('FV', [C]); return D('ALL', (C, v), D('EX', (N, v), ident(insN(v, C[1]))))
def inst(d, C, t):
    """from C = all F or ALL F in d to F(t), by a cut"""
    N = ng(C); s = C[0] == 'ALL'; F = insN(t, C[1]) if s else insn(t, C[1])
    return D('cut', C, d, D('EX' if s else 'ex', (N, t), ident(F)))
def comp(A):
    """EX X all x (x in X <-> A x), witness {x : A}"""
    S = ('set', A); a = newv('fv', [S])
    def eqv(T, up): p = ('in', ('bv', 0), T); return ('and', ('or', ng(p), up), ('or', ng(up), p))
    # A mentions no bound set variable: nothing to lift
    C = ('EX', ('all', eqv(('BV', 0), A))); B = ('all', eqv(S, A)); I = insn(a, B[1]); Aa = insn(a, A); p = ('in', a, S)
    l = D('or', (1, I[1]), D('or', (0, I[1]), D('set', ng(p), ident(Aa))))
    r = D('or', (1, I[2]), D('or', (0, I[2]), D('set', p, ident(Aa))))
    return C, D('EX', (C, S), D('all', (B, a), D('and', I, l, r)))
def subterms(X):
    """number terms and set terms without dangling indices"""
    out = []
    def go(x, s):
        c = x[0]
        if c in ('n', 'fv', 'S', '+', '*') and lc(x): out.append(x)
        if c in ('FV', 'set') and lc(x): out.append(x)
        for y in x[1:]:
            if isinstance(y, tuple): go(y, s)
    go(X, 0); return out
def abstr(X, t, p):
    """replace occurrences of t by the index of a new binder outside, each with probability p"""
    s = t[0] in ('FV', 'set')
    def go(x, k, K):
        if x == t and R.random() < p: return ('BV', K) if s else ('bv', k)
        c = x[0]
        if c in ('n', 'fv', 'bv', 'FV', 'BV'): return x
        if c == 'S': return (c, go(x[1], k, K))
        if c in BIN: return (c, go(x[1], k, K), go(x[2], k, K))
        return (c, go(x[1], k + (c in ('all', 'ex', 'set')), K + (c in ('ALL', 'EX'))))
    return go(X, 0, 0)
def pick(d): return R.choice(sorted(d.need, key=repr)) if d.need else fm(0, 0, 1)
def step(pool):
    d = R.choice(pool); q = R.random(); X = pick(d)
    if q < .1: return ident(fm(0, 0, 3))
    if q < .15: return comp(fm(1, 0, 2, False))[1]
    if q < .2:
        C, c = comp(fm(1, 0, 2, False)); Y = newv('FV', [C]); B = insN(Y, C[1])       # a use of comprehension
        e = R.choice(pool)
        k = D('or', (0, ('or', ng(B), X)), D('or', (1, ('or', ng(B), X)), d)) if X in d.need else ident(ng(B))
        G = k.need - {ng(B)}
        if fresh(Y, G): return D('cut', C, c, D('ALL', (ng(C), Y), k))
        return c
    if q < .3:
        i = R.randrange(2); Y = fm(0, 0, 1); return D('or', (i, ('or', X, Y) if i == 0 else ('or', Y, X)), d)
    if q < .36: e = R.choice(pool); return D('and', ('and', X, pick(e)), d, e)
    if q < .5:
        ts = subterms(X)
        if ts:
            t = R.choice(ts); s = t[0] in ('FV', 'set'); F = abstr(X, t, .7)
            if (insN(t, F) if s else insn(t, F)) != X: return None      # t itself below its replacement
            return D('EX' if s else 'ex', (('EX' if s else 'ex', F), t), d)
        return None
    if q < .72:
        vs = [v for v in fvs(X) if fresh(v, d.need - {X})] or [newv('FV', d.need)]
        v = R.choice(vs); s = v[0] == 'FV'; F = abstr(X, v, .5 if 'YinF' in O.MODE else 1)
        return D('ALL' if s else 'all', (('ALL' if s else 'all', F), v), d)
    if q < .78:
        if setq(X): return None
        ts = [t for t in subterms(X) if t[0] not in ('FV', 'set')]
        if not ts: return None
        t = R.choice(ts); A = abstr(X, t, .7)
        if insn(t, A) != X: return None
        return D('set', ('in', t, ('set', A)), d)
    if q < .92:
        c = [C for C in d.need if C[0] in ('all', 'ALL')]
        if not c: return None
        C = R.choice(sorted(c, key=repr))
        return inst(d, C, st(0, 0, 3) if C[0] == 'ALL' else tm(0))
    if q < .95:
        o = [(a, C) for a in pool for C in a.need if ng(C) in d.need]
        if not o: return None
        a, C = R.choice(sorted(o, key=lambda z: repr(z[1]))); return D('cut', C, a, d)
    # induction: either on any formula, or on "A(x) or not A(x)", or on "some set has x as a member"
    r = R.random()
    if r < .4: A = fm(1, 0, 2); e = R.choice(pool); a = d
    elif r < .7:
        F = fm(1, 0, 2); A = ('or', F, ng(F)); em = lambda t: (lambda G: D('or', (0, ('or', G, ng(G))), D('or', (1, ('or', G, ng(G))), ident(G))))(insn(t, F))
        a = em(Z); e = None
    else:
        A = ('EX', ('in', ('bv', 0), ('BV', 0))); a = D('EX', (A_ := insn(Z, A), ('set', ('eq', ('bv', 0), Z))), D('set', ('in', Z, ('set', ('eq', ('bv', 0), Z))), D('ax', [('eq', Z, Z)])))
        e = 0
    v = ('fv', R.randrange(4))
    if e is None: e = em(('S', v))
    if e == 0:
        # from v in Y to Sv in {x : ex y (y in Y and x = Sy)}
        Y = ('FV', 0); T_ = ('set', ('ex', ('and', ('in', ('bv', 0), Y), ('eq', ('bv', 1), ('S', ('bv', 0))))))
        p = ('in', ('S', v), T_); q_ = insn(('S', v), T_[1]); g = insn(v, q_[1])
        k = D('EX', (insn(('S', v), A), T_), D('set', p, D('ex', (q_, v), D('and', g, ident(g[1]), D('ax', [g[2]])))))
        e = D('ALL', (ng(insn(v, A)), Y), k)
    if not fresh(v, (e.need - {ng(insn(v, A)), insn(('S', v), A)}) | {('all', A)}): return None
    return D('ind', (A, v, R.choice([tm(0), nm(3), nm(4)])), a, e)
def rich():
    """em(F) for F with set quantifiers in front, generalised, then instantiated by set terms; and induction over it"""
    F = fm(0, 2, 3); Y, V = ('FV', 7), ('FV', 8)
    G = insN(Y, insN(V, F)) if False else mp(F, lambda l, k, K: (Y if l[1] == K else V) if l[0] == 'BV' and l[1] >= K else l)
    d = ident(G); C = ('or', G, ng(G)); d = D('or', (0, C), D('or', (1, C), d))
    for v in R.sample([Y, V], 2):
        X = next(iter(d.need)); d = D('ALL', (('ALL', abstr(X, v, 1)), v), d)
    if R.random() < .4:                                  # A(x) = the closed formula with a number term made variable
        X = next(iter(d.need)); a, b = ('fv', 5), ('fv', 6); ts = [t for t in subterms(X) if t[0] in ('n', 'fv')]
        if ts:
            A = abstr(X, R.choice(ts), 1); I = ident(insn(('S', b), A)); d1 = I
            d = D('ind', (A, b, nm(R.randrange(4))), d, d) if fresh(b, (d.need - {insn(('S', b), A)}) | {('all', A)}) else d
    for _ in range(R.randrange(1, 5)):
        c = [C for C in d.need if C[0] in ('all', 'ALL')]
        if not c: break
        C = R.choice(c); d = inst(d, C, st(0, 0, 3) if C[0] == 'ALL' else tm(0))
    return d
def derivation(k):
    if R.random() < .6:
        try:
            pool = [rich() for _ in range(3)]
            for _ in range(k):
                d = step(pool)
                if d: pool.append(d)
            return R.choice(pool)
        except AssertionError: cnt['rejected'] += 1
    pool = [ident(fm(0, 0, 3)) for _ in range(3)] + [comp(fm(1, 0, 2, False))[1]]
    for _ in range(k):
        try: d = step(pool)
        except AssertionError: cnt['rejected'] += 1; continue
        if d: cnt['rule ' + d.r] += 1; pool.append(d)
    return pool[-1]
def rval():
    for _ in range(50):
        S = red(('set', fm(1, 0, R.randrange(4), False)))
        S = ev({v: R.randrange(3) for v in NV} | {v: ('set', ('in', ('bv', 0), ('set', ('eq', ('bv', 0), nm(R.randrange(3)))))) for v in SV}, S)
        if isval(S): return S
    return EMPTY
def rho(): return {v: R.randrange(4) for v in NV} | {v: rval() for v in SV}
def nR(t, k):
    for _ in range(k): t = T('R', None, t)
    return t
def walk(t, lim, stats=True):
    for i in range(lim):
        k, P, W = t.hd
        if size(t.o) > LIM: cnt['left out: long ordinal'] += 1; return 'long'
        if k == 1: m = (rval() if R.random() < .5 else R.choice([0, 7, EMPTY, ('set', ('eq', ('+', Z, Z), Z))])) if P[0] == 'ALL' else R.randrange(5) if P[0] == 'all' else R.randrange(2)
        else: m = R.randrange(2)
        if k == 4:
            u = t
            while u.k == 'R' or u.k == 'E' : u = u.p[0]
            cnt['critical cut, set formula' if u.k == 'K' and u.a[0] in ('ALL', 'EX') else 'critical cut, other'] += 1
        if t.k == 'E' and t.p[0].hd[0] == 4:
            cnt['E over a critical cut'] += 1; cnt['max n at E'] = max(cnt['max n at E'], n(t.p[0].hd[1]))
            if n(t.p[0].hd[1]) == 0: cnt['E over a critical cut, n = 0'] += 1
        # the other premise too
        if k in (1, 4): check(t, 1 - m if isinstance(m, int) else 0); cnt['steps'] += 1
        c = check(t, m); cnt['steps'] += 1
        if c is None: cnt['ends in a true axiom'] += 1; return 'ok'
        t = c
    cnt['left out: long run'] += 1
if __name__ == '__main__':
    bad = collections.Counter()
    for j in range(NT):
        d = derivation(R.randrange(3, 25))
        cnt['derivations'] += 1; cnt['max bound'] = max(cnt['max bound'], d.b)
        try:
            for _ in range(3):
                t = T('L', (d, rho()))
                walk(t if R.random() < .3 else T('E', None, nR(t, d.b)), 400)
        except (Bad, AssertionError) as x: bad[repr(x)] += 1
    for k in sorted(cnt): print(k, cnt[k])
    print('FAILURES', dict(bad))
