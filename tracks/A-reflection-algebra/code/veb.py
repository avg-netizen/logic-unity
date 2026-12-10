"""A-R17.  Ordinal notations with the binary Veblen function, enough for values below phi(3,0).

An ordinal is a tuple of terms in non-increasing order; a term (k, b) stands for phi(k, b)
with phi(0, b) = w^b, phi(1, b) = e_b, and b not a fixed point of phi(k, .) (normal form).

Besides order, sum and the Veblen functions, this module has the two families of
operations that the valuations of unit forests (Theorem J) and of the level-two terms
(lean/LogicUnity/TrackA/LevelTwo.lean) use, in closed form:

    J(l, t)     the iteration hierarchy over  t -> t + w^t          (Lean: J)
    H(l, a, s)  the generator operator                               (Lean: H)

Closed forms used (kernel-checked instances in UnitRange.lean, Phi20Limit.lean,
PairLimit.lean; the general forms are by the same argument and are tested in
tests/test_round1.py against those instances):
    J(0, t) = t + w^t;   J(l, t) = e_(iota(t) + (-1 + w^(-1+l)))          for l >= 1,
    H(l, a, 0) = l + w^J(l, a);
    H(l, a, s) = phi(2, kappa(max(l, a)) + (-1 + w^(s-1)))               for s >= 1,
where iota(t) / kappa(t) is the least index z with t < e_z / t < phi(2, z).
"""
from __future__ import annotations

from functools import cmp_to_key, lru_cache

ZERO = ()


def phi(k, b):
    """phi(k, b) in normal form."""
    if len(b) == 1 and b[0][0] > k:
        return b
    return ((k, b),)


ONE = phi(0, ZERO)
OMEGA = phi(0, ONE)


@lru_cache(maxsize=None)
def cmp_term(s, t):
    (a, b), (c, d) = s, t
    if a == c:
        return cmp(b, d)
    if a < c:
        r = cmp(b, (t,))
        return -1 if r < 0 else (0 if r == 0 else 1)
    return -cmp_term(t, s)


@lru_cache(maxsize=None)
def cmp(x, y):
    for s, t in zip(x, y):
        r = cmp_term(s, t)
        if r:
            return r
    return (len(x) > len(y)) - (len(x) < len(y))


def lt(x, y):
    return cmp(x, y) < 0


def le(x, y):
    return cmp(x, y) <= 0


def vmax(x, y):
    return x if cmp(x, y) >= 0 else y


def add(x, y):
    if not y:
        return x
    keep = tuple(t for t in x if cmp_term(t, y[0]) >= 0)
    return keep + y


def nat(n):
    return (ONE[0],) * n


def is_finite(x):
    return all(t == ONE[0] for t in x)


def sub1(x):
    """-1 + x."""
    return x[1:] if x and is_finite(x) else x


def omega_pow(x):
    return phi(0, x)


def eps(x):
    return phi(1, x)


def index(k, t):
    """Least z with t < phi(k, z)."""
    if not t:
        return ZERO
    j, b = t[0]
    if j < k:
        return index(k, b)
    if j == k:
        return add(b, ONE)
    return add((t[0],), ONE)


def J(l, t):
    if not l:
        return add(t, omega_pow(t))
    return eps(add(index(1, t), sub1(omega_pow(sub1(l)))))


def H(l, a, s):
    if not s:
        return add(l, omega_pow(J(l, a)))
    return phi(2, add(index(2, vmax(l, a)), sub1(omega_pow(sub1(s)))))


def show(x):
    if not x:
        return "0"
    if is_finite(x):
        return str(len(x))
    out, i = [], 0
    while i < len(x):
        j = i
        while j < len(x) and x[j] == x[i]:
            j += 1
        k, b = x[i]
        if k == 0:
            s = "1" if not b else ("w" if b == ONE else "w^(%s)" % show(b))
        elif k == 1:
            s = "e_(%s)" % show(b)
        else:
            s = "phi(%d,%s)" % (k, show(b))
        out.append(s if j - i == 1 else ("%d" % (j - i) if s == "1" else "%s*%d" % (s, j - i)))
        i = j
    return " + ".join(out)


def sort_key():
    return cmp_to_key(cmp)
