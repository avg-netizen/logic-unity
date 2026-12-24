"""Comprehension and the set-quantifier axioms in the form with only ->, false, all, ALL (as the usual system in GtzStdRef), derived in S."""
import sys; sys.argv = ['x', '7', '0']
from run import *
FA = ('ne', Z, Z); im = lambda a, b: ('or', ng(a), b); no = lambda a: im(a, FA); TT = D('ax', [('eq', Z, Z)])
def both(a, b): return no(im(a, no(b)))
def dor(X, d):                                   # from a, b to a or b (both used up)
    return D('or', (0, X), D('or', (1, X), d))
def dboth(a, b, d, e): X = both(a, b); return D('or', (0, X), D('and', X[1], d, D('and', X[1][2], e, TT)))
def cmpr(A):
    p = lambda T: ('in', ('bv', 0), T); H = lambda T: both(im(p(T), A), im(A, p(T)))
    G = lambda T: ('all', H(T)); C = no(('ALL', no(G(('BV', 0))))); S = ('set', A); a = newv('fv', [S])
    q = ('in', a, S); Aa = insn(a, A); l = dor(im(q, Aa), D('set', ng(q), ident(Aa))); r = dor(im(Aa, q), D('set', q, ident(Aa)))
    d = D('all', (G(S), a), dboth(im(q, Aa), im(Aa, q), l, r))
    return C, D('or', (0, C), D('EX', (C[1], S), D('and', insN(S, C[1][1]), d, TT)))
bad = tot = 0
for _ in range(3000):
    A = fm(1, 0, 3, False); C, d = cmpr(A); assert d.need == {C}
    F = fm(0, 1, 3); F = ('and', F, ('in', Z, ('BV', 0))); Y = R.choice(SV); I = im(('ALL', F), insN(Y, F))
    e_ = dor(I, D('EX', (('EX', ng(F)), Y), ident(insN(Y, F)))); assert e_.need == {I}      # ALL X F -> F(Y)
    s, t = tm(0), tm(0); J = im(('eq', s, t), im(('in', s, Y), ('in', t, Y)))
    g = dor(J, dor(J[2], D('axS', (s, t, Y)))); assert g.need == {J}                        # s = t -> (s in Y -> t in Y)
    V = newv('FV', [('ALL', F), C]); K = im(FA, insN(V, F)); L = im(FA, ('ALL', F))                 # generalization: from C' -> F(V) to C' -> ALL X F
    P = D('or', (0, K), TT); f = D('cut', K, P, D('and', ng(K), ident(FA), ident(insN(V, F))))
    f = dor(L, D('ALL', (('ALL', F), V), f)); assert f.need <= {L}
    for x in (d, e_, g, f):
        tot += 1
        try: walk(T('E', None, nR(T('L', (x, rho())), x.b)), 400)
        except Bad: bad += 1
print(tot, 'derivations in the usual form; bad:', bad, dict((k, v) for k, v in cnt.items() if 'rule' not in k))
