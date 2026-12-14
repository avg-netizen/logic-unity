"""Bounded refutation tool for reflection systems on ordinals (2026-12-14, A-R988 follow-up).

The axiom (`Sys.reflect`, lean/LogicUnity/CrossRepo/ReflectionCertificatesClean.lean):
Act is a set of finite increasing lists of points, each with a step l.  For an active
list xs ++ [top] with step l and EVERY finite set F of points below top there is h on F,
strictly increasing on F, with h(y) = y for y in F below all of xs, h(xs[i+l]) = xs[i]
whenever xs[i+l] is in F, and such that every active list (any step) all of whose points
lie in F is sent by h to an active list with the same step.  Images are unbounded.

What this file does (EXECUTED evidence only, never a proof):
  * ordinals below epsilon_0 in hereditary Cantor normal form (`cmp`, `add`, left
    subtraction `sub`, `mul_nat`, `wpow`, `lev`), with self-tests;
  * `check(system, ...)`: for every active list L in a finite universe U (the lists the
    system generates from a small parameter box) and every F below top(L) built from
    the points of up to `max_lists` other active lists of U, the non-top points of L, and
    up to `extras` "pressure" points of U (nearest pool points below/above the points
    already chosen), with |F| <= k, search h by backtracking.
    Images of points that lie in an active list inside F are drawn from U' = the points
    of the active lists generated from a larger box (a point in an active list must go to
    a point at the same position of an active list of the same shape, so this is the
    natural candidate set).  Points of F in no active list inside F are not given images;
    they only need room, which is counted exactly (number of ordinals strictly between
    two images).  So a failure can only be an artefact of U' (or of the node budget), and
    every failure is retried with an even larger box and (for 'b free' systems, whose image
    candidates are not tied to list positions) once more with a dense local candidate pool (all points of the larger box plus z + w^e.n and trunc(z) + w^e.n
    around every point z of F, images tested directly with act) before it is reported.
  * PASS means: no counterexample among the F's tried, with images in U'.  That is
    bounded evidence.  FAIL means: for that (L, F) no h with images in the enlarged U'
    exists (the search is exhaustive over U' unless 'budget' is reported).

Run:
    python3 i1_reflect_check.py selftest
    python3 i1_reflect_check.py list
    python3 i1_reflect_check.py run NAME [NAME ...] [--k 7] [--lists 3] [--extras 1]
    python3 i1_reflect_check.py all            # every registered system, default bounds
"""
from __future__ import annotations

import argparse
import itertools
import random
import sys
import time
from functools import cmp_to_key, lru_cache

sys.setrecursionlimit(10000)

# ---------------------------------------------------------------- ordinals < epsilon_0
# An ordinal is a tuple of (exponent, coefficient), exponents strictly decreasing,
# exponents are ordinals of the same kind, coefficients positive ints.  0 = ().

Z = ()


def nat(n):
    return () if n == 0 else (((), n),)


ONE = nat(1)


def wpow(e):
    """omega^e"""
    return ((e, 1),)


W = wpow(ONE)


@lru_cache(maxsize=None)
def cmp(a, b):
    if a == b:
        return 0
    for (e, c), (f, d) in zip(a, b):
        r = cmp(e, f)
        if r:
            return r
        if c != d:
            return -1 if c < d else 1
    return (len(a) > len(b)) - (len(a) < len(b))


def lt(a, b):
    return cmp(a, b) < 0


def le(a, b):
    return cmp(a, b) <= 0


KEY = cmp_to_key(cmp)


def srt(xs):
    return sorted(xs, key=KEY)


@lru_cache(maxsize=None)
def add(a, b):
    if not b:
        return a
    e, d = b[0]
    out = []
    for f, c in a:
        r = cmp(f, e)
        if r > 0:
            out.append((f, c))
        elif r == 0:
            out.append((f, c + d))
            return tuple(out) + b[1:]
        else:
            break
    return tuple(out) + b


def adds(*xs):
    r = Z
    for x in xs:
        r = add(r, x)
    return r


@lru_cache(maxsize=None)
def sub(a, b):
    """Left subtraction: the c with b + c = a (requires b <= a)."""
    assert le(b, a), (show(b), show(a))
    i = 0
    while i < len(b) and a[i] == b[i]:
        i += 1
    if i == len(b):
        return a[i:]
    (e, c), (f, d) = a[i], b[i]
    r = cmp(e, f)
    if r > 0:
        return a[i:]
    assert r == 0 and c > d
    return ((e, c - d),) + a[i + 1:]


def mul_nat(a, n):
    if n == 0 or not a:
        return Z
    return ((a[0][0], a[0][1] * n),) + a[1:]


def is_finite(a):
    return not a or (len(a) == 1 and a[0][0] == ())


def fin(a):
    return 0 if not a else a[0][1]


def lev(a):
    """Exponent of the last CNF term (None for 0)."""
    return a[-1][0] if a else None


def lead(a):
    return a[0][0] if a else None


def is_limit(a):
    return bool(a) and a[-1][0] != ()


def is_principal(a):
    """additively principal: omega^e"""
    return len(a) == 1 and a[0][1] == 1


def divides_pow(beta, a):
    """omega^beta divides a"""
    return not a or le(beta, lev(a))


INF = float('inf')


def gap(a, b):
    """Number of ordinals strictly between a < b; a = None means 'below b' (count of [0, b))."""
    if a is None:
        return fin(b) if is_finite(b) else INF
    d = sub(b, a)
    return fin(d) - 1 if is_finite(d) else INF


def show(a):
    if not a:
        return '0'
    parts = []
    for e, c in a:
        if e == ():
            parts.append(str(c))
            continue
        if e == ONE:
            base = 'w'
        else:
            s = show(e)
            base = 'w^' + (s if ('+' not in s and '.' not in s) else '(' + s + ')')
        parts.append(base + ('.%d' % c if c > 1 else ''))
    return '+'.join(parts)


def showl(xs):
    return '[' + ', '.join(show(x) for x in xs) + ']'


def ords(exps, maxterms, maxcoef):
    """All ordinals with <= maxterms CNF terms, exponents from exps, coefficients <= maxcoef."""
    exps = srt(set(exps))[::-1]
    out = [Z]
    for n in range(1, maxterms + 1):
        for es in itertools.combinations(exps, n):
            for cs in itertools.product(range(1, maxcoef + 1), repeat=n):
                out.append(tuple(zip(es, cs)))
    return srt(set(out))


# ---- Carlson's pure <=_1 below epsilon_0 (closed form, Lean: R1Calculator.semantic_endpoint)
@lru_cache(maxsize=None)
def P(a):
    """principalSum: P(0)=0, P(w^e.n + rest) = (w^e + P(e)).n + P(rest)"""
    if not a:
        return Z
    (e, n), rest = a[0], a[1:]
    return add(mul_nat(add(wpow(e), P(e)), n), P(rest))


def endpoint(a):
    return add(a, P(lev(a) if a else Z))


def le1(a, b):
    """a <=_1 b  iff  a <= b <= endpoint(a)"""
    return le(a, b) and le(b, endpoint(a))


def selftest():
    rnd = random.Random(1)
    two, three = nat(2), nat(3)
    w2 = wpow(two)
    ww = wpow(W)
    assert lt(nat(5), W) and lt(W, add(W, ONE)) and add(ONE, W) == W
    assert add(W, W) == mul_nat(W, 2) and add(adds(W, ONE), W) == mul_nat(W, 2)
    assert sub(mul_nat(W, 3), adds(mul_nat(W, 2), ONE)) == W
    assert lt(w2, ww) and lt(ww, wpow(ww)) and lt(wpow(add(W, ONE)), wpow(mul_nat(W, 2)))
    assert gap(W, add(W, three)) == 2 and gap(nat(3), W) == INF and gap(None, nat(4)) == 4
    assert show(adds(mul_nat(ww, 2), W, three)) == 'w^w.2+w+3'
    assert endpoint(W) == add(W, ONE)
    assert endpoint(w2) == add(w2, two)
    assert endpoint(ww) == adds(ww, W, ONE)
    assert le1(W, add(W, ONE)) and not le1(W, add(W, two)) and not le1(add(W, ONE), add(W, two))
    pool = ords([Z, ONE, two, W, add(W, ONE), w2], 3, 2)
    pool = pool + [add(x, y) for x in pool[::7] for y in pool[::5]]
    pool = srt(set(pool))
    for _ in range(4000):
        a, b, c = (rnd.choice(pool) for _ in range(3))
        assert add(add(a, b), c) == add(a, add(b, c))
        assert le(a, add(a, b)) and le(b, add(a, b))
        if b:
            assert lt(a, add(a, b))
        x, y = srt([a, b])
        assert add(x, sub(y, x)) == y
        assert (cmp(a, b) > 0) == (cmp(b, a) < 0)
        if lt(a, b) and lt(b, c):
            assert lt(a, c)
    for i, x in enumerate(pool):            # sorting agrees with cmp
        if i:
            assert lt(pool[i - 1], x)
    print('selftest ok: %d pool ordinals, 4000 random algebra checks' % len(pool))


# ---------------------------------------------------------------- systems
class System:
    """act(lst, step) -> bool on arbitrary ordinal lists; gen(level) yields active lists
    (tuples) for level 'U' (lists to check), 'V' (image candidates), 'V2' (enlarged)."""

    def __init__(self, name, desc, act, gen, shapes=((3, 1),), dense=False):
        self.name, self.desc, self.act_, self.gen_, self.shapes = name, desc, act, gen, shapes
        self.dense = dense        # retry failures with a dense local pool (for 'b free' systems)
        self._cache = {}

    def act(self, lst, l):
        return self.act_(tuple(lst), l)

    def lists(self, level):
        if level not in self._cache:
            out = set()
            for lst, l in self.gen_(level):
                lst = tuple(lst)
                if self.act(lst, l):
                    out.add((lst, l))
            if level != 'U':
                out |= self.lists('U') if level == 'V' else self.lists('V')
            self._cache[level] = out
        return self._cache[level]


SYSTEMS = {}


def register(s):
    SYSTEMS[s.name] = s
    return s


def inc(xs):
    return all(lt(a, b) for a, b in zip(xs, xs[1:]))


# ----- parameter boxes
w2_ = mul_nat(W, 2)
w3_ = mul_nat(W, 3)
two, three = nat(2), nat(3)
w2, w3 = wpow(two), wpow(three)
ww = wpow(W)


def box_ords(level):
    if level == 'U':
        return ords([Z, ONE, two], 3, 3)
    if level == 'V':
        return ords([Z, ONE, two, three], 3, 4)
    return ords([Z, ONE, two, three, nat(4), W], 3, 5)


# (a) S0
def act_S0(x, l):
    return l == 1 and len(x) == 3 and is_limit(x[0]) and x[1] == add(x[0], ONE) and x[2] == add(x[0], two)


def gen_S0(level):
    for lam in box_ords(level):
        if is_limit(lam):
            yield (lam, add(lam, ONE), add(lam, two)), 1


register(System('S0', '[lam, lam+1, lam+2], lam a limit', act_S0, gen_S0))

# (b) S0 + [w^2, w^2+w, w^2+w+1] - [w^2+w, w^2+w+1, w^2+w+2]
B_ADD = (w2, add(w2, W), adds(w2, W, ONE))
B_DEL = (add(w2, W), adds(w2, W, ONE), adds(w2, W, two))


def act_S0b(x, l):
    if l == 1 and x == B_ADD:
        return True
    return act_S0(x, l) and x != B_DEL


def gen_S0b(level):
    yield B_ADD, 1
    yield from gen_S0(level)


register(System('S0b', 'S0 + [w^2,w^2+w,w^2+w+1] - [w^2+w,w^2+w+1,w^2+w+2]', act_S0b, gen_S0b))


# controls: systems the tool must refute
def act_S0plus(x, l):
    return (l == 1 and x == B_ADD) or act_S0(x, l)


register(System('CTL1', 'control: S0 + [w^2,w^2+w,w^2+w+1] (A-R988: must fail at [w^2+w,..])', act_S0plus, gen_S0b))
BAD1 = (add(W, ONE), add(W, two), add(W, three))
register(System('CTL2', 'control: the single triple [w+1,w+2,w+3] (must fail)',
                lambda x, l: l == 1 and x == BAD1, lambda level: [(BAD1, 1)]))


# (c) translation system
def act_T(x, l):
    if l != 1 or len(x) != 3 or not inc(x) or not is_principal(x[0]):
        return False
    alpha = x[0][0][0]
    if not alpha:
        return False
    d = sub(x[1], x[0])
    if not is_principal(d):
        return False
    gamma = d[0][0]
    return lt(gamma, alpha) and x[2] == add(x[1], d) and divides_pow(add(ONE, gamma), alpha)


def exp_box(level):
    if level == 'U':
        return ords([Z, ONE, two], 2, 2)
    if level == 'V':
        return ords([Z, ONE, two, three], 2, 3)
    return ords([Z, ONE, two, three, W], 3, 3)


def gen_T(level):
    E = exp_box(level)
    for alpha in E:
        for gamma in E:
            if alpha and lt(gamma, alpha):
                x, d = wpow(alpha), wpow(gamma)
                yield (x, add(x, d), add(add(x, d), d)), 1


register(System('T', '[x, x+d, x+d.2], x=w^a, d=w^g, g<a, w^(1+g) | a', act_T, gen_T))


def gen_T_big(level):
    E = {'U': exp_box('V'), 'V': exp_box('V2'),
         'V2': ords([Z, ONE, two, three, W, add(W, ONE), w2_], 3, 3)}[level]
    for alpha in E:
        for gamma in E:
            if alpha and lt(gamma, alpha):
                x, d = wpow(alpha), wpow(gamma)
                yield (x, add(x, d), add(add(x, d), d)), 1


register(System('T+', 'system T on a larger box (exponents with 2 terms, coefficients <= 3)', act_T, gen_T_big))


# (d) exponent arithmetic progressions
def act_EP(x, l):
    if l != 1 or len(x) != 3 or not all(is_principal(y) for y in x) or not inc(x):
        return False
    a, b, c = (y[0][0] for y in x)
    if not is_principal(a):
        return False
    mu = a[0][0]
    if not is_limit(mu):
        return False
    d = sub(b, a)
    return is_principal(d) and lt(d, a) and c == add(b, d)


def mu_box(level):
    if level == 'U':
        return [W, mul_nat(W, 2), w2]
    if level == 'V':
        return [W, mul_nat(W, 2), mul_nat(W, 3), w2, add(w2, W), ww]
    return [W, mul_nat(W, 2), mul_nat(W, 3), w2, add(w2, W), mul_nat(w2, 2), w3, ww, add(ww, W)]


def gen_EP(level):
    G = exp_box(level) + mu_box(level)
    for mu in mu_box(level):
        a = wpow(mu)
        for g in G:
            if lt(g, mu):
                d = wpow(g)
                yield (wpow(a), wpow(add(a, d)), wpow(add(add(a, d), d))), 1


register(System('EP', '[w^a, w^(a+d), w^(a+2d)], a=w^mu, mu limit, d=w^g<a', act_EP, gen_EP))


# ----- (e) candidates of my own design, generated from a pool by scanning triples
def pool_e(level):
    if level == 'U':
        base = ords([Z, ONE, two, W], 2, 2)
    elif level == 'V':
        base = ords([Z, ONE, two, three, W, add(W, ONE)], 3, 2)
    else:
        base = ords([Z, ONE, two, three, W, add(W, ONE), mul_nat(W, 2), w2], 3, 3)
    return srt(set(base))


def gen_scan(pool_fn, shape_filter=None):
    def gen(level):
        pool = pool_fn(level)
        for i, a in enumerate(pool):
            for j in range(i + 1, len(pool)):
                b = pool[j]
                if shape_filter and not shape_filter(a, b):
                    continue
                for c in pool[j + 1:]:
                    yield (a, b, c), 1
    return gen


def diff_gen(pool_fn, dpool_fn):
    """triples [a, a+u, a+u+v] with a from pool, u, v from dpool"""
    def gen(level):
        A, D = pool_fn(level), dpool_fn(level)
        for a in A:
            for u in D:
                if not u:
                    continue
                b = add(a, u)
                for v in D:
                    if v:
                        yield (a, b, add(b, v)), 1
    return gen


def dpool(level):
    if level == 'U':
        return ords([Z, ONE, two, W], 1, 1) + [mul_nat(W, 2), add(W, ONE)]
    if level == 'V':
        return ords([Z, ONE, two, three, W, add(W, ONE)], 2, 2)
    return ords([Z, ONE, two, three, W, add(W, ONE), mul_nat(W, 2), w2], 2, 3)


def apool(level):
    if level == 'U':
        return ords([Z, ONE, two, W], 2, 2)
    if level == 'V':
        return ords([Z, ONE, two, three, W, add(W, ONE)], 3, 2)
    return ords([Z, ONE, two, three, W, add(W, ONE), mul_nat(W, 2), w2], 3, 3)


def tri(x, l):
    return l == 1 and len(x) == 3 and inc(x)


def mod_pow(a, beta):
    """the part of a's CNF with exponents < beta (a = A + B, w^beta | A, B < w^beta)"""
    return tuple(t for t in a if lt(t[0], beta))


register(System('G0', '[a,b,c] with c-a a power of w', lambda x, l: tri(x, l) and is_principal(sub(x[2], x[0])),
                diff_gen(apool, dpool)))
register(System('G0p', '[a,b,c] with b-a and c-a powers of w',
                lambda x, l: tri(x, l) and is_principal(sub(x[2], x[0])) and is_principal(sub(x[1], x[0])),
                diff_gen(apool, dpool)))


def act_G1(x, l):
    """aligned blocks: c = a + w^e, w^e | a"""
    if not tri(x, l):
        return False
    d = sub(x[2], x[0])
    return is_principal(d) and divides_pow(d[0][0], x[0])


register(System('G1', '[a,b,c], c=a+w^e, w^e | a (aligned blocks; laminar, no overlaps)', act_G1,
                diff_gen(apool, dpool)))


def act_G2(x, l):
    """b-a = w^eta, c-b = w^theta, eta < theta, a mod w^eta in {0} u principal"""
    if not tri(x, l):
        return False
    u, v = sub(x[1], x[0]), sub(x[2], x[1])
    if not (is_principal(u) and is_principal(v) and lt(u, v)):
        return False
    m = mod_pow(x[0], u[0][0])
    return (not m) or is_principal(m)


register(System('G2', '[a,a+w^h,a+w^h+w^t], h<t, a mod w^h in {0, principal}', act_G2, diff_gen(apool, dpool)))


def act_G3(x, l):
    """b-a = w^eta, c-b = w^theta, eta < theta, w^eta | a"""
    if not tri(x, l):
        return False
    u, v = sub(x[1], x[0]), sub(x[2], x[1])
    return is_principal(u) and is_principal(v) and lt(u, v) and divides_pow(u[0][0], x[0])


register(System('G3', '[a,a+w^h,a+w^h+w^t], h<t, w^h | a', act_G3, diff_gen(apool, dpool)))


# ----- Carlson <=_1 candidates (coordinator's addition)
def r1pool(level):
    """first points and the points of their <=_1 intervals"""
    if level == 'U':
        firsts = [W, w2, ww, wpow(add(W, ONE)), wpow(w2), wpow(ww), add(ww, W), add(wpow(ww), ww)]
    elif level == 'V':
        firsts = ords([Z, ONE, two, W, add(W, ONE), w2, ww], 2, 2)
        firsts = [wpow(e) for e in firsts] + firsts + [add(wpow(ww), x) for x in ords([Z, ONE, two, W, w2, ww], 2, 2)]
    else:
        E = ords([Z, ONE, two, three, W, add(W, ONE), mul_nat(W, 2), w2, add(w2, W), ww, wpow(add(W, ONE))], 2, 2)
        firsts = [wpow(e) for e in E] + E + [add(wpow(ww), x) for x in E] + [add(wpow(wpow(add(W, ONE))), x) for x in E[:40]]
    pts = set()
    for a in firsts:
        e = endpoint(a)
        pts.add(a)
        pts.add(e)
        # all points of [a, endpoint(a)] of the form a + (prefix of P(lev a)) + n
        d = sub(e, a)
        acc = a
        for t in d:
            for c in range(0, t[1] + 1):
                y = add(acc, mul_nat(((t[0], 1),), c)) if c else acc
                pts.add(y)
                pts.add(add(y, ONE))
                pts.add(add(y, two))
            acc = add(acc, (t,))
    return srt(pts)


def r1gen(level):
    pool = r1pool(level)
    for i, a in enumerate(pool):
        e = endpoint(a)
        for j in range(i + 1, len(pool)):
            b = pool[j]
            if lt(e, b):
                break
            for c in pool[j + 1:]:
                if lt(endpoint(a), c) and lt(endpoint(b), c):
                    break
                yield (a, b, c), 1


register(System('R1a', 'x <=1 y and y <=1 z', lambda x, l: tri(x, l) and le1(x[0], x[1]) and le1(x[1], x[2]), r1gen))
register(System('R1b', 'x <=1 z', lambda x, l: tri(x, l) and le1(x[0], x[2]), r1gen))
register(System('R1c', 'x <=1 y <=1 z and z <= endpoint(x)',
                lambda x, l: tri(x, l) and le1(x[0], x[1]) and le1(x[1], x[2]) and le(x[2], endpoint(x[0])), r1gen))


def act_R1d(x, l):
    """x<=1 y<=1 z, z - y = y - x (u -> y + (u - x) maps [x,y) onto [y,z)), and the shift
    preserves <=1-endpoints relative to the block: endpoint(y + t) - y = endpoint(x + t) - x
    is implied for t>0; for t=0 require endpoint(y) - y = endpoint(x) - x restricted below z."""
    if not (tri(x, l) and le1(x[0], x[1]) and le1(x[1], x[2])):
        return False
    d = sub(x[1], x[0])
    if x[2] != add(x[1], d):
        return False
    ex, ey = sub(endpoint(x[0]), x[0]), sub(endpoint(x[1]), x[1])
    # <=1-isomorphism of [x,y) onto [y,z) over points below x: the interval of x, cut at y,
    # must look like the interval of y cut at z.
    cx = ex if lt(ex, d) else d
    cy = ey if lt(ey, d) else d
    return cx == cy


register(System('R1d', 'x<=1 y<=1 z, z-y = y-x, shift [x,y)->[y,z) a <=1-isomorphism', act_R1d, r1gen))


# ----- twoLeaf-directed families (b free: activity depends on the first and last point)
def trunc_last(x):
    """x = X0 + w^lev(x): return X0"""
    e, c = x[-1]
    return x[:-1] + (((e, c - 1),) if c > 1 else ())


def rich(bases, ex, coefs=(1, 2), limits_only=True):
    pts = set()
    for x in bases:
        pts.add(x)
        X0, lam = trunc_last(x), lev(x)
        for e in ex:
            for n in coefs:
                if lt(e, lam):
                    y = add(X0, mul_nat(wpow(e), n))
                    pts.add(y)
                    for f in ex:
                        if lt(f, e):
                            pts.add(add(y, wpow(f)))
                y = add(x, mul_nat(wpow(e), n))
                pts.add(y)
                for f in ex:
                    if lt(f, e):
                        pts.add(add(y, wpow(f)))
    if limits_only:
        pts = {y for y in pts if is_limit(y)}
    return srt(pts)




def tl_pool(level):
    if level == 'U':
        return rich([wpow(w2_)], [ONE, two, W, add(W, ONE)], (1,))
    if level == 'V':
        return rich([wpow(w2_), wpow(add(W, ONE)), wpow(add(w2_, ONE))],
                    [ONE, two, three, W, add(W, ONE), add(W, two)], (1, 2))
    return rich([wpow(w2_), wpow(add(W, ONE)), wpow(add(W, two)), wpow(add(w2_, ONE)), wpow(w3_)],
                [ONE, two, three, W, add(W, ONE), add(W, two), w2_, add(w2_, ONE)], (1, 2))


def bfree_gen(pool_fn, R):
    def gen(level):
        pool = pool_fn(level)
        for i, a in enumerate(pool):
            for k in range(i + 2, len(pool)):
                c = pool[k]
                if R(a, c):
                    for b in pool[i + 1:k]:
                        yield (a, b, c), 1
    return gen


def interval(g):
    def R(a, c):
        return is_limit(a) and lt(a, c) and lt(c, add(a, wpow(g(lev(a)))))
    return R


INT_G = {
    'lam': ('c < a + w^lev(a)', lambda m: m),
    'lam1': ('c < a + w^(lev(a)+1)', lambda m: add(m, ONE)),
    'lam2': ('c < a + w^(lev(a)+2)', lambda m: add(m, two)),
    'lamx2': ('c < a + w^(lev(a).2)', lambda m: mul_nat(m, 2)),
    'wlam': ('c < a + w^(w^lev(a))', lambda m: wpow(m)),
}
for key, (d, g) in INT_G.items():
    R = interval(g)
    register(System('INT-' + key, '[a,b,c], a limit, b free, ' + d + ' (pool around w^(w.2))',
                    (lambda R: lambda x, l: tri(x, l) and all(is_limit(y) for y in x) and R(x[0], x[2]))(R),
                    bfree_gen(tl_pool, R), dense=True))


def lv_R(a, c):
    """span below w^(lev(a)) after removing w-many levels: lev(a) >= w + lead(c - a)"""
    return is_limit(a) and lt(a, c) and le(add(W, lead(sub(c, a))), lev(a))


register(System('LVw', '[a,b,c], b free, lev(a) >= w + lead(c-a) (depth reserve w)',
                lambda x, l: tri(x, l) and all(is_limit(y) for y in x) and lv_R(x[0], x[2]),
                bfree_gen(tl_pool, lv_R), dense=True))
register(System('G0L', '[a,b,c] limits, b free, c-a a power of w (pool around w^(w.2))',
                lambda x, l: tri(x, l) and all(is_limit(y) for y in x) and is_principal(sub(x[2], x[0])),
                bfree_gen(tl_pool, lambda a, c: lt(a, c) and is_principal(sub(c, a))), dense=True))


def div_w(z):
    """the zeta' with z = w.zeta' + n (order type of the limit points below z, z >= 0)"""
    out = []
    for e, c in z:
        if e == ():
            continue
        out.append((sub(e, ONE) if is_finite(e) else e, c))
    return tuple(out)


def act_wlamG(x, l):
    """INT-wlam graded by nesting room: w + otp(limits in [b, c)) <= lev(a)"""
    if not (tri(x, l) and all(is_limit(y) for y in x)):
        return False
    a, b, c = x
    return lt(c, add(a, wpow(wpow(lev(a))))) and le(add(W, div_w(sub(c, b))), lev(a))


def gen_wlamG(level):
    pool = tl_pool(level)
    for i, a in enumerate(pool):
        for j in range(i + 1, len(pool)):
            for c in pool[j + 1:]:
                yield (a, pool[j], c), 1


register(System('INT-wlamG', 'INT-wlam graded: also w + otp(limit points in [b,c)) <= lev(a)', act_wlamG,
                gen_wlamG, dense=True))


def lead_R(a, c):
    """same omega-power block: lead(a) = lead(c), a limit and not a power of w"""
    return is_limit(a) and not is_principal(a) and lt(a, c) and lead(a) == lead(c)


register(System('LEAD', '[a,b,c], b free, a limit non-principal, lead(a) = lead(c) (same w^lam-block)',
                lambda x, l: tri(x, l) and lead_R(x[0], x[2]), bfree_gen(tl_pool, lead_R), dense=True))


def lead2_R(a, c):
    return lead_R(a, c) and divides_pow(W, a)


register(System('LEADw', 'LEAD with w^w | a (first points of lev >= w)',
                lambda x, l: tri(x, l) and lead2_R(x[0], x[2]), bfree_gen(tl_pool, lead2_R), dense=True))


def coord_T(gk):
    """coordinator's family: [a, a+d, c], d = w^e principal, lev(a) >= gk(e, lead(c-a))"""
    def act(x, l):
        if not tri(x, l) or not is_limit(x[0]):
            return False
        d = sub(x[1], x[0])
        if not is_principal(d):
            return False
        return le(gk(d[0][0], lead(sub(x[2], x[0]))), lev(x[0]))
    return act


CT = {
    'CT1': ('lev(a) >= w + lead(c-a)', lambda e, s: add(W, s)),
    'CT2': ('lev(a) >= w.2 + lead(c-a)', lambda e, s: add(w2_, s)),
    'CT3': ('lev(a) >= lead(c-a) + 1', lambda e, s: add(s, ONE)),
}
for key, (d, g) in CT.items():
    actf = coord_T(g)
    register(System(key, '[a,a+w^e,c] (b principal step), ' + d, actf,
                    (lambda actf: lambda level: (((a, b, c), 1) for a, b, c in
                                                 itertools.combinations(tl_pool2(level), 3)))(actf)))


def tl_pool2(level):
    if level == 'U':
        return rich([wpow(mul_nat(W, 3))], [ONE, W, w2_, add(w2_, ONE)], (1,))
    if level == 'V':
        return rich([wpow(mul_nat(W, 3)), wpow(add(w2_, ONE)), wpow(add(w2_, two))],
                    [ONE, two, W, add(W, ONE), w2_, add(w2_, ONE), add(w2_, two)], (1,))
    return rich([wpow(mul_nat(W, 3)), wpow(add(w2_, ONE)), wpow(add(w2_, two)), wpow(add(mul_nat(W, 3), ONE))],
                [ONE, two, W, add(W, ONE), w2_, add(w2_, ONE), add(w2_, two), mul_nat(W, 3)], (1, 2))


# ---------------------------------------------------------------- the checker
class VIndex:
    def __init__(self, lists):
        self.pos, self.prefix = {}, {}
        for lst, l in lists:
            n = len(lst)
            for j, y in enumerate(lst):
                self.pos.setdefault((n, l, j), set()).add(y)
                self.prefix.setdefault((n, l), set()).add(lst[:j + 1])
        self.pos = {k: srt(v) for k, v in self.pos.items()}
        self.npoints = len({y for lst, _ in lists for y in lst})


def inner_lists(sysm, Fs):
    out = []
    for n, l in sysm.shapes:
        for sub_ in itertools.combinations(Fs, n):
            if sysm.act(sub_, l):
                out.append((sub_, l))
    return out


def find_h(sysm, L, l, F, vi, budget=200000, free_pool=None):
    """Search h for the active list L (step l) and finite F below top(L).
    Returns (status, h or info) with status in 'ok', 'fail', 'budget'."""
    xs = L[:-1]
    x0 = xs[0]
    Fs = srt(F)
    forced = {}
    for y in Fs:
        if lt(y, x0):
            forced[y] = y
    for i in range(len(xs) - l):
        if xs[i + l] in F:
            forced[xs[i + l]] = xs[i]
    inner = inner_lists(sysm, Fs)
    member = {}
    for idx, (M, ml) in enumerate(inner):
        for j, y in enumerate(M):
            member.setdefault(y, []).append((idx, j))
    rel = [y for y in Fs if y in forced or y in member]
    cands = {}
    for y in rel:
        if y in forced:
            cands[y] = [forced[y]]
            continue
        s = None
        for idx, j in member[y]:
            M, ml = inner[idx]
            p = set(vi.pos.get((len(M), ml, j), []))
            s = p if s is None else s & p
        cands[y] = srt(s)
        if free_pool is not None:
            # second pass: every point of a dense local pool is a candidate; only complete
            # image lists are tested (with act), so no list-index artefact remains
            cands[y] = free_pool
        if not cands[y]:
            return 'fail', dict(inner=inner, forced=forced, reason='no candidate image for %s' % show(y))
    # free points between consecutive relevant points
    nfree_before = {}
    cnt = 0
    for y in Fs:
        if y in forced or y in member:
            nfree_before[y] = cnt
            cnt = 0
        else:
            cnt += 1
    h = {}
    stats = dict(nodes=0, blame={})

    def ok_lists(y):
        for idx, j in member.get(y, []):
            M, ml = inner[idx]
            img = tuple(h[z] for z in M[:j + 1])
            if free_pool is not None:
                if j == len(M) - 1 and not sysm.act(img, ml):
                    stats['blame'][idx] = stats['blame'].get(idx, 0) + 1
                    return False
                continue
            if img not in vi.prefix.get((len(M), ml), ()):
                if not (j == len(M) - 1 and sysm.act(img, ml)):
                    stats['blame'][idx] = stats['blame'].get(idx, 0) + 1
                    return False
        return True

    def rec(i, prev):
        if i == len(rel):
            return True
        stats['nodes'] += 1
        if stats['nodes'] > budget:
            raise TimeoutError
        y = rel[i]
        need = nfree_before[y]
        for c in cands[y]:
            if prev is not None and not lt(prev, c):
                continue
            if gap(prev, c) < need:
                continue
            h[y] = c
            if ok_lists(y) and rec(i + 1, c):
                return True
            del h[y]
        return False

    try:
        found = rec(0, None)
    except TimeoutError:
        return 'budget', dict(inner=inner, forced=forced, nodes=stats['nodes'])
    if found:
        # verify independently
        for y, z in itertools.combinations(rel, 2):
            assert lt(h[y], h[z])
        for M, ml in inner:
            assert sysm.act(tuple(h[z] for z in M), ml), 'image not active'
        return 'ok', h
    blame = max(stats['blame'], key=stats['blame'].get) if stats['blame'] else None
    return 'fail', dict(inner=inner, forced=forced, nodes=stats['nodes'],
                        blame=inner[blame] if blame is not None else None)


def enumerate_F(L, ulists, pool, k, max_lists, extras, cap, rng):
    top, xs = L[-1], L[:-1]
    x0 = xs[0]
    inner = [M for M, _ in ulists if lt(M[-1], top) and le(x0, M[-1]) and M != L]
    combos = []
    exhaustive = True
    for r in range(0, max_lists + 1):
        n = 1
        for t in range(r):
            n = n * (len(inner) - t) // (t + 1)
        if n <= cap:
            combos.extend(itertools.combinations(inner, r))
        else:
            exhaustive = False
            for _ in range(cap):
                combos.append(tuple(rng.sample(inner, r)))
    pool_below = [y for y in pool if lt(y, top)]
    seen = set()
    for combo in combos:
        P = set(y for M in combo for y in M)
        if len(P) > k:
            continue
        near = set()
        for z in list(P) + list(xs) + [top]:
            below = [y for y in pool_below if lt(y, z) and y not in P]
            above = [y for y in pool_below if lt(z, y) and y not in P]
            if below:
                near.add(below[-1])
            if above:
                near.add(above[0])
        near = srt(near)
        for e in range(0, extras + 1):
            for ex in itertools.combinations(near, e):
                base = P | set(ex)
                if len(base) > k:
                    continue
                rest = [x for x in xs if x not in base]
                room = k - len(base)
                m = min(room, len(rest))
                for xsub in itertools.combinations(rest, m):
                    F = frozenset(base | set(xsub))
                    if F not in seen:
                        seen.add(F)
                        yield F
    if not exhaustive:
        yield None   # marker


def pressure_pool(points):
    """Points of the lists plus points just below / above them: z+1, z+w, and
    trunc(z) + w^e.n for exponents e below the last exponent of z (cofinal-type points)."""
    exps = {Z, ONE, two, W}
    for z in points:
        for e, _ in z:
            exps.add(e)
    out = set(points)
    for z in points:
        out.add(add(z, ONE))
        out.add(add(z, W))
        if is_limit(z):
            (lam, c) = z[-1]
            t = z[:-1] + (((lam, c - 1),) if c > 1 else ())
            for e in exps:
                if lt(e, lam):
                    for n in (1, 2):
                        out.add(add(t, mul_nat(wpow(e), n)))
    return out


def local_pool(F, L, base):
    """base points plus, for every point z of F and L, the points z + w^e.n and
    trunc(z) + w^e.n (n <= 3) for exponents e from {0,1,2,w} and the exponents (and their
    exponents) occurring in F; this makes the room just below and above every point dense."""
    exps = {Z, ONE, two, W}
    pts = set(F) | set(L)
    for z in pts:
        for e, _ in z:
            exps.add(e)
            for f, _ in e:
                exps.add(f)
    out = set(base) | pts
    for z in pts:
        bases = [z] + ([trunc_last(z)] if z else [])
        for b in bases:
            for e in exps:
                for n in (1, 2, 3):
                    y = add(b, mul_nat(wpow(e), n))
                    out.add(y)
                    for f in exps:
                        if lt(f, e):
                            out.add(add(y, wpow(f)))
    return srt(out)


def check(sysm, k=7, max_lists=3, extras=1, cap=400, budget=200000, tmax=600, retry_max=60, seed=0,
          rtmax=None, stop_after=None):
    t0 = time.time()
    rng = random.Random(seed)
    U = sorted(sysm.lists('U'), key=lambda t: (len(t[0]), [KEY(y) for y in t[0]]))
    V = sysm.lists('V')
    vi = VIndex(V)
    pool = srt(pressure_pool({y for M, _ in U for y in M}) | set(box_ords('U')))
    nF = nb = 0
    sampled = truncated = False
    fails = []
    for L, l in U:
        if time.time() - t0 > tmax:
            truncated = True
            break
        for F in enumerate_F(L, U, pool, k, max_lists, extras, cap, rng):
            if F is None:
                sampled = True
                continue
            nF += 1
            st, info = find_h(sysm, L, l, F, vi, budget)
            if st == 'budget':
                nb += 1
            elif st == 'fail':
                fails.append((L, l, F, info))
    # retry failures with the enlarged candidate set, smallest F first
    fails.sort(key=lambda t: len(t[2]))
    real = []
    retried = 0
    v2n = None
    if fails:
        vi2 = VIndex(sysm.lists('V2'))
        v2n = vi2.npoints
        v2pts = {y for M, _ in sysm.lists('V2') for y in M}
        t1 = time.time()
        for L, l, F, info in fails[:retry_max]:
            if rtmax is not None and time.time() - t1 > rtmax:
                break
            if stop_after is not None and len(real) >= stop_after:
                break
            retried += 1
            st, info2 = find_h(sysm, L, l, F, vi2, budget)
            if st == 'fail' and sysm.dense:
                lp = local_pool(F, L, v2pts)
                st, info2 = find_h(sysm, L, l, F, vi2, budget * 4, free_pool=lp)
            if st == 'fail':
                real.append((L, l, F, info2))
            elif st == 'budget':
                nb += 1
    res = dict(system=sysm.name, desc=sysm.desc, lists=len(U), vpoints=vi.npoints, F=nF, budget=nb,
               first_fail=len(fails), retried=retried, fails=real, sampled=sampled, truncated=truncated,
               overlaps=overlaps(U), twoleaf=twoleaf(U), secs=time.time() - t0, v2points=v2n,
               badlists=len({L for L, _, _, _ in fails}))
    return res


def overlaps(U):
    trip = {M for M, l in U if len(M) == 3 and l == 1}
    by_first = {}
    for M in trip:
        by_first.setdefault(M[:2], []).append(M)
    out = []
    for p, q, r in trip:
        for M in by_first.get((q, r), []):
            out.append((p, q, r, M[2]))
    return out


def twoleaf(U):
    """pairs [x,y,z], [x,z,w] (siblings sharing the first point, the first's top = the second's middle)"""
    trip = {M for M, l in U if len(M) == 3 and l == 1}
    by_xy = {}
    for M in trip:
        by_xy.setdefault(M[:2], []).append(M)
    out = []
    for x, y, z in trip:
        for M in by_xy.get((x, z), []):
            out.append((x, y, z, M[2]))
    return out


def report(res, maxfail=5):
    lines = []
    unresolved = res['first_fail'] - res['retried']
    if res['fails']:
        verdict = 'FAIL (EXECUTED counterexample, bounded)'
    elif unresolved or res['budget']:
        verdict = ('INCONCLUSIVE (EXECUTED): no confirmed counterexample, but %d failing (L,F) not '
                   'retried and %d search-budget hits' % (unresolved, res['budget']))
    else:
        verdict = 'PASS (EXECUTED, bounded evidence only)'
    lines.append('== %s: %s' % (res['system'], res['desc']))
    lines.append('   %s' % verdict)
    lines.append('   active lists checked: %d; image candidate points |U\'| = %d%s; F tried: %d%s; '
                 'search budget hits: %d; %.1fs'
                 % (res['lists'], res['vpoints'],
                    (' (enlarged to %d for retries)' % res['v2points']) if res['v2points'] else '',
                    res['F'], ' (list-combos sampled)' if res['sampled'] else '', res['budget'], res['secs']))
    lines.append('   (L,F) failing with U\': %d (on %d distinct lists); retried with enlarged U\': %d; '
                 'still failing: %d%s' % (res['first_fail'], res['badlists'], res['retried'], len(res['fails']),
                                          '; RUN TRUNCATED by time limit' if res['truncated'] else ''))
    ov = res['overlaps']
    lines.append('   chain pairs [p,q,r],[q,r,s] in U: %d%s' % (
        len(ov), (' e.g. p,q,r,s = ' + showl(ov[0])) if ov else ''))
    tl = res['twoleaf']
    lines.append('   twoLeaf pairs [x,y,z],[x,z,w] in U: %d%s' % (
        len(tl), (' e.g. x,y,z,w = ' + showl(tl[0])) if tl else ''))
    for L, l, F, info in res['fails'][:maxfail]:
        lines.append('   counterexample: list %s /%d, F = %s' % (showl(L), l, showl(srt(F))))
        lines.append('     active lists inside F: %s' % '; '.join(showl(M) for M, _ in info['inner']))
        lines.append('     forced: %s' % ', '.join('%s->%s' % (show(a), show(b)) for a, b in
                                                    sorted(info['forced'].items(), key=lambda t: KEY(t[0]))))
        if info.get('blame'):
            lines.append('     list whose image most often failed: %s' % showl(info['blame'][0]))
        if info.get('reason'):
            lines.append('     %s' % info['reason'])
    if len(res['fails']) > maxfail:
        lines.append('   ... %d more counterexamples' % (len(res['fails']) - maxfail))
    return '\n'.join(lines)


def run_cases():
    """Hand-found (L, F) pairs, checked with the dense local pool (exhaustive over it)."""
    o2 = lambda k: add(w2, mul_nat(W, k))
    x = wpow(wpow(W))
    xw = wpow(w2)
    cases = [
        ('CTL1', B_DEL, [w2, add(w2, W), adds(w2, W, ONE)]),
        ('EP', (wpow(wpow(W)) if False else wpow(ww), wpow(add(ww, W)), wpow(add(ww, w2_))),
         [wpow(ww), wpow(add(ww, ONE)), wpow(add(ww, two)), wpow(add(ww, W))]),
        ('R1a', (xw, add(xw, w2), adds(xw, w2, two)), [xw, add(xw, w2), adds(xw, w2, ONE)]),
        ('INT-wlam', (o2(1), o2(3), o2(4)), [add(w2, ONE), o2(1), o2(2), o2(3)]),
        ('LEAD', (adds(wpow(add(W, ONE)), W), adds(wpow(add(W, ONE)), w2), adds(wpow(add(W, ONE)), ww)),
         [adds(wpow(add(W, ONE)), W), adds(wpow(add(W, ONE)), W, ONE), adds(wpow(add(W, ONE)), w2)]),
    ]
    for name, L, F in cases:
        sysm = SYSTEMS[name]
        F = frozenset(F)
        assert sysm.act(L, 1), (name, 'list not active')
        lp = local_pool(F, L, {y for M, _ in sysm.lists('V2') for y in M}) if sysm.dense else None
        st, info = find_h(sysm, L, 1, F, VIndex(sysm.lists('V2')), 2000000, free_pool=lp)
        print('%-9s list %s  F %s  -> %s (%s)' % (name, showl(L), showl(srt(F)), st,
              'dense pool %d points' % len(lp) if lp else 'enlarged U\' %d points' % VIndex(sysm.lists('V2')).npoints))
        if st != 'ok':
            print('          active lists inside F: %s' % '; '.join(showl(M) for M, _ in info['inner']))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd')
    ap.add_argument('names', nargs='*')
    ap.add_argument('--k', type=int, default=7)
    ap.add_argument('--lists', type=int, default=3)
    ap.add_argument('--extras', type=int, default=1)
    ap.add_argument('--cap', type=int, default=400)
    ap.add_argument('--budget', type=int, default=50000)
    ap.add_argument('--tmax', type=float, default=240)
    ap.add_argument('--retry', type=int, default=100000, help='max failing (L,F) to retry')
    ap.add_argument('--rtmax', type=float, default=600, help='time cap for retries (s)')
    ap.add_argument('--stop', type=int, default=8, help='stop retrying after this many confirmed failures')
    a = ap.parse_args()
    if a.cmd == 'selftest':
        selftest()
        return
    if a.cmd == 'cases':
        run_cases()
        return
    if a.cmd == 'list':
        for s in SYSTEMS.values():
            print('%-6s %s' % (s.name, s.desc))
        return
    names = list(SYSTEMS) if a.cmd == 'all' else a.names
    print('Bounds: |F| <= %d, up to %d other active lists + the non-top points of the list + up to %d '
          'pressure points per F. PASS = no counterexample within these bounds and the image set U\' '
          '(bounded evidence, not a proof). A failure is reported only if it survives an enlarged U\'; '
          'it may still be an artefact of U\' being too small.' % (a.k, a.lists, a.extras))
    for n in names:
        res = check(SYSTEMS[n], a.k, a.lists, a.extras, a.cap, a.budget, a.tmax, a.retry, rtmax=a.rtmax,
                    stop_after=a.stop)
        print(report(res))
        sys.stdout.flush()


if __name__ == '__main__':
    main()
