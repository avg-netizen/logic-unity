"""1. The all-rule of section 1 read literally ("Y does not occur in the rest"): a derivation of the empty sequent, and the step that fails.
2. Set terms with a number variable bound outside: all y EX X all x (x in X <-> A(x, y)), instantiated twice.
3. The orders e, w at the places named in the note, for random ordinals."""
import sys; MODE_ = sys.argv[1:] ; sys.argv = ['x', '5', '0', 'YinF' if 'lit' in MODE_ else '']
from run import *
Y = ('FV', 0); X0 = ('BV', 0); z = Z
def i(a, T): return ('in', a, T)
if 'lit' in MODE_:
    C = ('or', i(z, Y), ng(i(z, Y))); d = D('or', (0, C), D('or', (1, C), ident(i(z, Y))))
    d = D('ALL', (('ALL', ('or', i(z, X0), ng(i(z, Y)))), Y), d)              # Y is still free in the principal formula
    print('end sequent', set(d.need))
    N = ('set', ('ne', ('bv', 0), ('bv', 0))); V = ('set', ('eq', ('bv', 0), ('bv', 0)))
    d = inst(d, next(iter(d.need)), N)
    P = next(iter(d.need)); d = D('ALL', (('ALL', abstr(P, Y, 1)), Y), d); d = inst(d, next(iter(d.need)), V)
    P = next(iter(d.need)); print('end sequent', P)                           # 0 in N or 0 not in V: false
    e = D('and', ng(P), D('set', ng(P)[1], D('ax', [('eq', z, z)])), D('set', ng(P)[2], D('ax', [('eq', z, z)])))
    d = D('cut', P, d, e); print('end sequent of the whole:', set(d.need))
    t = T('E', None, nR(T('L', (d, {})), d.b))
    for k in range(1000):
        try: t = check(t, 0)
        except Bad as x: print('step', k, ':', x); break
else:
    y, x = ('fv', 0), ('bv', 0); A = i(('+', x, y), ('set', ('ex', ('eq', ('bv', 1), ('*', ('bv', 0), nm(2))))))       # x + y is even
    C, c = comp(A); d = D('all', (('all', abstr(C, y, 1)), y), c); print('end sequent', set(d.need), 'closed', all(closed(Q) for Q in d.need))
    G = next(iter(d.need)); d1 = inst(d, G, nm(1)); d2 = inst(d, G, ('*', ('fv', 2), ('fv', 1))); P, Q = next(iter(d1.need)), next(iter(d2.need))
    d = D('and', ('and', P, Q), d1, d2); d = D('cut', ('and', P, Q), d, ident(('and', P, Q)))
    for q in range(300): walk(T('L', (d, rho())), 2000); walk(T('E', None, T('L', (d1, rho()))) if d1.b == 0 else T('E', None, nR(T('L', (d1, rho())), d1.b)), 2000)
    print(d1.b, d.b, dict(cnt))
    def ro(k): return () if k == 0 or R.random() < .2 else plus(ro(k - 1), R.choice([lambda: ONE, lambda: OM, lambda: w(ro(k - 1)), lambda: e(ro(k - 1))])())
    n_ = 0
    for q in range(200000):
        a, b, g = ro(3), ro(3), ro(3); assert nf(plus(a, b)) and nf(w(a)) and nf(e(a)) and cmp(a, w(a)) < 0 and cmp(w(a), e(a)) <= 0
        assert cmp(a, b) == cmp(w(a), w(b)) == cmp(e(a), e(b)) == cmp(plus(a, g), plus(b, g))
        if cmp(a, g) < 0 and cmp(b, g) < 0:
            n_ += 1; u = plus(e(a), e(b))
            assert cmp(plus(w(a), w(b)), w(g)) < 0
            for _ in range(5): assert cmp(u, e(g)) < 0; u = w(u)
    print('orders: 200000 triples,', n_, 'with a, b < g: no failure')
