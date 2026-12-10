"""A-R28.  Ordinal notations with the binary Veblen function, levels being ordinals.

An ordinal is a tuple of terms in non-increasing order; a term (a, b) stands for phi(a, b),
where a and b are again ordinals of this kind and b is not a fixed point of phi(a, .)
(normal form).  phi(0, b) = w^b.  Every ordinal below Gamma_0 has exactly one notation.

Same operations as veb.py (whose levels are integers); `of_veb` converts.
"""
from __future__ import annotations

from functools import lru_cache

ZERO = ()


@lru_cache(maxsize=None)
def cmp_term(s, t):
    (a, b), (c, d) = s, t
    r = cmp(a, c)
    if r == 0:
        return cmp(b, d)
    if r < 0:
        q = cmp(b, (t,))
        return -1 if q < 0 else (0 if q == 0 else 1)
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


def phi(a, b):
    """phi(a, b) in normal form."""
    if len(b) == 1 and cmp(b[0][0], a) > 0:
        return b
    return ((a, b),)


ONE = phi(ZERO, ZERO)
OMEGA = phi(ZERO, ONE)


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
    return phi(ZERO, x)


def eps(x):
    return phi(ONE, x)


def index(a, t):
    """Least z with t < phi(a, z)."""
    if not t:
        return ZERO
    j, b = t[0]
    r = cmp(j, a)
    if r < 0:
        return index(a, b)
    if r == 0:
        return add(b, ONE)
    return add((t[0],), ONE)


def J(l, t):
    if not l:
        return add(t, omega_pow(t))
    return eps(add(index(ONE, t), sub1(omega_pow(sub1(l)))))


def of_veb(x):
    """Convert a notation of veb.py (integer levels)."""
    return tuple((nat(k), of_veb(b)) for k, b in x)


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
        a, b = x[i]
        if not a:
            s = "1" if not b else ("w" if b == ONE else "w^(%s)" % show(b))
        elif a == ONE:
            s = "e_(%s)" % show(b)
        else:
            s = "phi(%s,%s)" % (show(a), show(b))
        out.append(s if j - i == 1 else ("%d" % (j - i) if s == "1" else "%s*%d" % (s, j - i)))
        i = j
    return " + ".join(out)
