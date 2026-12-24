"""Second reader's program for gentzen-sets, written from sections 1-3 of the note alone.
Syntax: locally nameless, two kinds of indices (numbers, sets). Trees are objects with cached header, end sequent, ordinal, bounds.
MODE switches build deliberate errors in."""
import random, sys
from functools import lru_cache, cmp_to_key
sys.setrecursionlimit(100000)
MODE = set()

# ---------- syntax
def nm(k): return ('n', k)
Z = nm(0)
BIN = {'+', '*', 'eq', 'ne', 'and', 'or', 'in', 'ni'}
def mp(x, f, k=0, K=0):
    """f(leaf, k, K) at the leaves n fv bv FV BV; k, K = number of binders passed."""
    c = x[0]
    if c in ('n', 'fv', 'bv', 'FV', 'BV'): return f(x, k, K)
    if c == 'S': return ('S', mp(x[1], f, k, K))
    if c in BIN: return (c, mp(x[1], f, k, K), mp(x[2], f, k, K))
    if c in ('all', 'ex', 'set'): return (c, mp(x[1], f, k + 1, K))
    if c in ('ALL', 'EX'): return (c, mp(x[1], f, k, K + 1))
    raise ValueError(x)
@lru_cache(None)
def red(x):
    """closed number terms to numerals, everywhere"""
    c = x[0]
    if c in ('n', 'fv', 'bv', 'FV', 'BV'): return x
    if c == 'S':
        a = red(x[1]); return nm(a[1] + 1) if a[0] == 'n' else ('S', a)
    if c in BIN:
        a, b = red(x[1]), red(x[2])
        if c == '+' and a[0] == b[0] == 'n': return nm(a[1] + b[1])
        if c == '*' and a[0] == b[0] == 'n': return nm(a[1] * b[1])
        return (c, a, b)
    return (c, red(x[1]))
@lru_cache(None)
def leaves(x):
    s = set()
    def f(l, k, K): s.add((l[0], l[1], l[0] == 'bv' and l[1] >= k, l[0] == 'BV' and l[1] >= K)); return l
    mp(x, f); return frozenset(s)
def fvs(x): return {('fv', l[1]) for l in leaves(x) if l[0] == 'fv'} | {('FV', l[1]) for l in leaves(x) if l[0] == 'FV'}
def closed(x): return not fvs(x) and not any(l[2] or l[3] for l in leaves(x))
def lc(x): return not any(l[2] or l[3] for l in leaves(x))
def insn(t, F): return mp(F, lambda l, k, K: t if l == ('bv', k) else l)
def insN(T, F): return mp(F, lambda l, k, K: T if l == ('BV', K) else l)
@lru_cache(None)
def setq(x): return x[0] in ('ALL', 'EX') or any(setq(y) for y in x[1:] if isinstance(y, tuple))
def isval(B): return isinstance(B, tuple) and B[0] == 'set' and not setq(B) and closed(B) and ('raw' in MODE or red(B) == B)
EMPTY = ('set', ('ne', Z, Z))
def val(B): return B if isval(B) else EMPTY
def get(r, l): 
    v = r.get(l)
    if l[0] == 'fv': return nm(v if isinstance(v, int) else 0)
    return val(v)
def ev(r, x):
    if 'raw' in MODE:                      # values are put in as they are, after the evaluation of the number terms
        y = red(mp(x, lambda l, k, K: get(r, l) if l[0] == 'fv' else l)); return mp(y, lambda l, k, K: get(r, l) if l[0] == 'FV' else l)
    if 'oneindex' in MODE:                 # one list of values for both sorts: the last entry with the index counts
        return red(mp(x, lambda l, k, K: get({l: last(r, l[1])}, l) if l[0] in ('fv', 'FV') else l))
    return red(mp(x, lambda l, k, K: get(r, l) if l[0] in ('fv', 'FV') else l))
def last(r, i):
    v = None
    for l in r:
        if l[1] == i: v = r[l]
    return v
DU = {'eq': 'ne', 'and': 'or', 'all': 'ex', 'ALL': 'EX', 'in': 'ni'}; DU.update({b: a for a, b in list(DU.items())})
@lru_cache(None)
def ng(C):
    c = C[0]
    if c in ('eq', 'ne', 'in', 'ni'): return (DU[c],) + C[1:]
    return (DU[c],) + tuple(ng(y) for y in C[1:])
@lru_cache(None)
def h(C):
    c = C[0]
    if c in ('eq', 'ne', 'in', 'ni'): return 0
    if c in ('ALL', 'EX'): return h(C[1]) + 1
    m = max(h(y) for y in C[1:]); return 0 if m == 0 else m + 1
@lru_cache(None)
def n(C):
    c = C[0]
    if c in ('eq', 'ne'): return 0
    if c in ('in', 'ni'): assert C[2][0] == 'set'; return n0(C[2][1]) + 1
    return max(n0(y) for y in C[1:]) + 1
@lru_cache(None)
def n0(C):
    c = C[0]
    if c in ('eq', 'ne'): return 0
    if c in ('in', 'ni'): return n0(C[2][1]) + 1 if C[2][0] == 'set' else 0
    return max(n0(y) for y in C[1:]) + 1
def lit(C): return C[0] in ('eq', 'ne')
def tru(C): return lit(C) and (C[1] == C[2]) == (C[0] == 'eq')
def fls(C): return lit(C) and not tru(C)
def cj(C): return C[0] in ('and', 'all', 'ALL', 'in')
def sub(C, m):
    c = C[0]
    if c in ('and', 'or'): return C[1] if m == 0 else C[2]
    if c in ('all', 'ex'): return red(insn(nm(m if isinstance(m, int) else 0), C[1]))
    if c in ('ALL', 'EX'): return insN(val(m), C[1]) if 'raw' in MODE else red(insN(val(m), C[1]))
    A = red(insn(C[1], C[2][1])); return A if c == 'in' else ng(A)

# ---------- ordinals: descending tuples of (b, c) = phi(b, c), b in {0, 1}
@lru_cache(None)
def ct(p, q):
    if p == q: return 0
    (a, x), (b, y) = p, q
    if a == b: return cmp(x, y)
    if a < b: return cmp(x, (q,))
    return -ct(q, p)
@lru_cache(None)
def cmp(x, y):
    for p, q in zip(x, y):
        c = ct(p, q)
        if c: return c
    return (len(x) > len(y)) - (len(x) < len(y))
KEY = cmp_to_key(ct)
def plus(x, y): return tuple(sorted(x + y, key=KEY, reverse=True))
ONE = ((0, ()),); OM = ((0, ONE),)
def w(a): return ((0, plus(a, ONE)),)
def e(a): return w(a) if 'e=w' in MODE else ((1, plus(a, ONE)),)
@lru_cache(None)
def nf(x):
    return all(nf(c) and cmp(c, ((b, c),)) < 0 for b, c in x) and all(ct(x[i], x[i + 1]) >= 0 for i in range(len(x) - 1))
def size(x): return sum(1 + size(c) for _, c in x)
E0 = ((1, ()),); TOP = ((1, E0),)

# ---------- derivations: need, Der by construction
class D:
    __slots__ = ('r', 'a', 'p', 'need', 'o', 'b')
    def __init__(s, r, a, *p):
        s.r, s.a, s.p = r, a, p
        N = [q.need for q in p]; one = ONE
        if r == 'ax': s.need = frozenset(a); s.o = one
        elif r == 'axS':
            t, u, T = a; s.need = frozenset([('ne', t, u), ('ni', t, T), ('in', u, T)]); s.o = one if 'axS=1' in MODE else OM
        elif r == 'or': i, C = a; s.need = N[0] - {C[1 + i]} | {C}
        elif r == 'and': C = a; s.need = N[0] - {C[1]} | (N[1] - {C[2]}) | {C}
        elif r == 'ex': C, t = a; s.need = N[0] - {insn(t, C[1])} | {C}
        elif r == 'EX': C, T = a; assert lc(T) and not setq(T); s.need = N[0] - {insN(T, C[1])} | {C}
        elif r == 'all':
            C, v = a; R = N[0] - {insn(v, C[1])}; assert fresh(v, R | {C}); s.need = R | {C}
        elif r == 'ALL':
            C, v = a; R = N[0] - {insN(v, C[1])}
            assert fresh(v, R if 'YinF' in MODE else R | {C}); s.need = R | {C}
        elif r == 'set': C = a; A = insn(C[1], C[2][1]); assert not setq(C[2]); s.need = N[0] - {A if C[0] == 'in' else ng(A)} | {C}
        elif r == 'ind':
            A, v, t = a; R = N[1] - {ng(insn(v, A)), insn(('S', v), A)}; assert fresh(v, R | {('all', A)})
            s.need = N[0] - {insn(Z, A)} | R | {insn(t, A)}
        elif r == 'cut': C = a; s.need = N[0] - {C} | (N[1] - {ng(C)})
        assert all(lc(X) for X in s.need), (r, a)
        if p:
            o = ()
            for q in p: o = plus(o, q.o)
            s.o = w(o) if r == 'ind' else plus(o, one)
        s.b = max([q.b for q in p] + [h(a[0]) if r == 'ind' else h(a) if r == 'cut' else 0])
def fresh(v, G): return all(v not in fvs(X) for X in G)

# ---------- trees
def upd(r, v, m): r = dict(r); r.pop(v, None); r[v] = m; return r
class T:
    """kinds: L(d, r)  I(C)  J(C, m)  R(t)  K(C, t, u)  E(t); up = upper tree"""
    __slots__ = ('k', 'a', 'p', 'up', 'o', 'b', '_e', '_h')
    def __init__(s, k, a, *p):
        s.k, s.a, s.p, s._e, s._h = k, a, p, None, None
        s.up = k != 'E' and all(q.up for q in p)
        if k == 'L': s.o, s.b = a[0].o, a[0].b
        elif k == 'I': s.o, s.b = ONE * (2 * n(a) + 1), 0; assert h(a) == 0 and closed(a)
        elif k == 'J': s.o, s.b = ONE * (2 * n(a[0])), 0
        elif k == 'R': s.o, s.b = w(p[0].o), max(p[0].b - 1, 0)
        elif k == 'E': assert p[0].up and p[0].b == 0; s.o, s.b = e(p[0].o), 0
        elif k == 'K':
            assert p[0].up == p[1].up and closed(a); s.o = plus(p[0].o, p[1].o)
            if s.up: s.b = max(p[0].b, p[1].b, h(a))
            else: assert h(a) == 0; s.b = max(p[0].b, p[1].b, n(a))
    @property
    def e(s):
        if s._e is None:
            k = s.k
            if k == 'L': E = {ev(s.a[1], X) for X in s.a[0].need}
            elif k == 'I': E = {s.a, ng(s.a)}
            elif k == 'J': E = {sub(s.a[0], s.a[1]), ng(s.a[0])}
            elif k == 'K': E = (s.p[0].e - {s.a}) | (s.p[1].e - {ng(s.a)})
            else: E = s.p[0].e
            s._e = frozenset(X for X in E if not fls(X))
        return s._e
    @property
    def hd(s):
        """(kind, formula, witness): 0 axiom, 1 all-like, 2 ex-like, 3 rep, 4 cut"""
        if s._h is None: s._h = s.head()
        return s._h
    def head(s):
        k = s.k
        if k == 'L':
            d, r = s.a; q = d.r
            if q == 'ax': return (0, next(ev(r, X) for X in d.a if tru(ev(r, X))), None)
            if q == 'axS':
                X = ev(r, ('ne', d.a[0], d.a[1])); return (0, X, None) if tru(X) else (3, None, None)
            if q == 'or': return (2, ev(r, d.a[1]), d.a[0])
            if q in ('and',): return (1, ev(r, d.a), None)
            if q in ('all', 'ALL'): return (1, ev(r, d.a[0]), None)
            if q == 'ex': return (2, ev(r, d.a[0]), ev(r, d.a[1])[1])
            if q == 'EX': return (2, ev(r, d.a[0]), ev(r, d.a[1]))
            if q == 'set': return (1 if d.a[0] == 'in' else 2, ev(r, d.a), 0)
            return (3, None, None)
        if k == 'I':
            C = s.a
            if lit(C): return (0, C if tru(C) else ng(C), None)
            return (1, C if cj(C) else ng(C), None)
        if k == 'J': return (2, ng(s.a[0]), s.a[1])
        x = s.p[0].hd
        if k in 'RE': return (3, None, None) if x[0] == 4 else x
        if x[0] < 3 and x[1] == s.a:
            if x[0] == 0: return (3, None, None)
            y = s.p[1].hd
            if y[0] < 3 and y[1] == ng(s.a): return (4, sub(s.a, x[2] if x[0] == 2 else y[2]), x[2] if x[0] == 2 else y[2])
            return y
        return x
    def ch(s, m):
        k = s.k
        if k == 'L':
            d, r = s.a; q = d.r
            if q == 'axS': return T('I', ev(r, ('in', d.a[1], d.a[2])))
            if q == 'and': return T('L', (d.p[0 if m == 0 else 1], r))
            if q in ('all', 'ALL'): return T('L', (d.p[0], upd(r, d.a[1], m)))
            if q == 'cut': return T('K', ev(r, d.a), T('L', (d.p[0], r)), T('L', (d.p[1], r)))
            if q == 'ind':
                A, v, t = d.a; t0 = T('L', (d.p[0], r)); B = ev(r, ('all', A))
                for i in range(ev(r, t)[1]): t0 = T('K', sub(B, i), t0, T('L', (d.p[1], upd(r, v, i))))
                return t0
            return T('L', (d.p[0], r))
        if k == 'I': C = s.a if cj(s.a) else ng(s.a); return T('J', (C, m))
        if k == 'J': return T('I', sub(s.a[0], s.a[1]))
        x = s.p[0].hd
        if k == 'R':
            if x[0] == 4: return T('K', x[1], T('R', None, s.p[0].ch(0)), T('R', None, s.p[0].ch(1)))
            return T('R', None, s.p[0].ch(m))
        if k == 'E':
            if x[0] == 4:
                t = T('K', x[1], T('E', None, s.p[0].ch(0)), T('E', None, s.p[0].ch(1)))
                for _ in range(max(n(x[1]) - ('R-1' in MODE), 0)): t = T('R', None, t)
                return t
            return T('E', None, s.p[0].ch(m))
        if x[0] < 3 and x[1] == s.a:
            if x[0] == 0: return s.p[1]
            y = s.p[1].hd
            if y[0] < 3 and y[1] == ng(s.a):
                W = x[2] if x[0] == 2 else y[2]
                return T('K', s.a, s.p[0].ch(W), s.p[1]) if m == 0 else T('K', s.a, s.p[0], s.p[1].ch(W))
            return T('K', s.a, s.p[0], s.p[1].ch(m))
        return T('K', s.a, s.p[0].ch(m), s.p[1])

class Bad(Exception): pass
def need(c, why):
    if not c: raise Bad(why)
def check(t, m, big=6000):
    """the step lemma at t for the premise m; gives the premise, or None at an axiom"""
    k, P, W = t.hd
    if k < 3: need(P in t.e, 'principal formula not in the end sequent')
    if k == 0: need(tru(P), 'axiom without true literal'); return None
    if k == 1: need(cj(P), 'kind 1'); add = sub(P, m)
    elif k == 2: need(not cj(P) and not lit(P), 'kind 2'); add = sub(P, W)
    elif k == 4:
        add = P if m == 0 else ng(P)
        need(h(P) <= max(t.b - 1, 0) if t.up else h(P) == 0 and n(P) < t.b, 'rank of the critical cut')
    else: add = None
    c = t.ch(m)
    need(c.up == t.up, 'sort'); need(c.b <= t.b, 'bound rises')
    need(cmp(c.o, t.o) < 0, 'ordinal does not fall')
    need(nf(c.o) and cmp(c.o, TOP) < 0 and c.o, 'normal form')
    for X in c.e - t.e: need(X == add, 'end sequent')
    need('raw' in MODE or all(closed(X) and red(X) == X for X in c.e), 'open or not evaluated')
    return c
