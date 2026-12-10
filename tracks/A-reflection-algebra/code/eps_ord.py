"""A-R09.  Ordinals below epsilon_(epsilon_0): Cantor normal forms with epsilon numbers.

An ordinal is a tuple of (principal, coefficient) with strictly decreasing principals.
A principal number is ("w", e) -- w^e with e an ordinal that is not an epsilon number
(e = () gives 1) -- or ("e", i) -- epsilon_i.  Indices i are ordinals of the same kind
(in use: below epsilon_0).  Tuples are compared with `cmp`, not with Python's order.
"""
from __future__ import annotations

from functools import cmp_to_key

ZERO = ()


def nat(n):
    return ((("w", ()), n),) if n else ()


ONE = nat(1)


def eps(i):
    return ((("e", i), 1),)


def is_eps(a):
    return len(a) == 1 and a[0][0][0] == "e" and a[0][1] == 1


def omega_pow(e):
    return e if is_eps(e) else ((("w", e), 1),)


OMEGA = omega_pow(ONE)


def cmp_principal(p, q):
    if p[0] == q[0]:
        return cmp(p[1], q[1])
    if p[0] == "w":                       # w^e against epsilon_i: compare e with epsilon_i
        return cmp(p[1], ((q, 1),))
    return -cmp_principal(q, p)


def cmp(a, b):
    for (p, c), (q, d) in zip(a, b):
        r = cmp_principal(p, q)
        if r:
            return r
        if c != d:
            return -1 if c < d else 1
    return (len(a) > len(b)) - (len(a) < len(b))


KEY = cmp_to_key(cmp)


def lt(a, b):
    return cmp(a, b) < 0


def add(a, b):
    if not b:
        return a
    lead, c = b[0]
    keep = 0
    while keep < len(a) and cmp_principal(a[keep][0], lead) > 0:
        keep += 1
    if keep < len(a) and cmp_principal(a[keep][0], lead) == 0:
        return a[:keep] + ((lead, a[keep][1] + c),) + b[1:]
    return a[:keep] + b


def iota(t):
    """Least index i with epsilon_i > t."""
    if not t:
        return ZERO
    p = t[0][0]
    if p[0] == "e":
        return add(p[1], ONE)
    return iota(p[1])


def g(t):
    """One graft: t -> t + w^t."""
    return add(t, omega_pow(t))


def minus_one(a):
    """-1 + a for a >= 1."""
    if a and a[-1][0] == ("w", ()) and len(a) == 1:
        return nat(a[0][1] - 1)
    return a                               # infinite: -1 + a = a


def J(lam, t):
    """g iterated w^lam times from t (suprema at limits):  lam = 0: t + w^t;
    lam >= 1: epsilon_(iota(t) + (-1 + w^(-1+lam)))."""
    if not lam:
        return g(t)
    nu = omega_pow(minus_one(lam))
    return eps(add(iota(t), minus_one(nu)))


def show(a):
    if not a:
        return "0"
    out = []
    for p, c in a:
        if p == ("w", ()):
            out.append(str(c))
            continue
        s = "e_" + (show(p[1]) if len(show(p[1])) < 3 else "(" + show(p[1]) + ")") if p[0] == "e" else \
            ("w" if p[1] == ONE else "w^(" + show(p[1]) + ")")
        out.append(s if c == 1 else s + "*" + str(c))
    return " + ".join(out)
