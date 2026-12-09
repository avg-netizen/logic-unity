"""Ordinals below epsilon_0 in hereditary Cantor normal form, and the pure-R1 endpoint.

Representation: a CNF is a tuple of (exponent_CNF, positive_coefficient) pairs with strictly
decreasing exponents; () is 0.  Python's tuple order on this representation is the ordinal
order.

P (the "principal sum") and the endpoint  lh(a) = a + P(last exponent of a)  follow the
arithmetic recorded in logic-lineages/lanes/L3-embeddings/scripts/r1_patterns.py and
proofs/C05-endpoint-size-R1.txt (INHERITED; re-implemented here, not imported).  That
lh(a) is the largest b with a <=_1 b in Carlson's R_1 is Carlson's / Wilken's theorem and
is an external input: nothing in this file proves it.
"""
from __future__ import annotations

from functools import lru_cache

ZERO = ()


def nat(n: int):
    return (((), n),) if n else ZERO


def power(e, c: int = 1):
    return ((e, c),)


ONE = nat(1)
OMEGA = power(ONE)


def add(a, b):
    if not b:
        return a
    lead, c = b[0]
    keep = 0
    while keep < len(a) and a[keep][0] > lead:
        keep += 1
    if keep < len(a) and a[keep][0] == lead:
        return a[:keep] + ((lead, a[keep][1] + c),) + b[1:]
    return a[:keep] + b


def left_sub(a, b):
    """The c with a + c = b, for a <= b."""
    assert a <= b
    i = 0
    while i < len(a) and i < len(b) and a[i] == b[i]:
        i += 1
    if i == len(a):
        return b[i:]
    (e, ca), (e2, cb) = a[i], b[i]
    if e2 == e:
        return ((e, cb - ca),) + b[i + 1:]
    return b[i:]


@lru_cache(maxsize=None)
def P(a):
    """P(0) = 0,  P(w^e * c + t) = (w^e + P(e)) * c + P(t)."""
    if not a:
        return ZERO
    e, c = a[0]
    term = add(power(e), P(e))
    term = ((term[0][0], term[0][1] * c),) + term[1:]
    return add(term, P(a[1:]))


def last_exp(a):
    return a[-1][0]


def endpoint(a):
    """lh(a): a + P(last exponent of a); 0 for a = 0."""
    return add(a, P(last_exp(a))) if a else ZERO


def resembles(a, b) -> bool:
    """a <=_1 b in pure R_1 below epsilon_0 (by the external theorem)."""
    return a <= b <= endpoint(a)


@lru_cache(maxsize=None)
def e_star(D):
    """The least e with P(e) >= D."""
    if not D:
        return ZERO
    d, c = D[0]
    t = D[1:]
    if not d:
        return nat(c)
    Pd = P(d)
    if Pd >= t:
        return power(d, c)
    return add(power(d, c), e_star(left_sub(Pd, t)))


def round_up(cur, e):
    """The least x >= cur, x > 0, all of whose exponents are >= e (e > 0); cur if e = 0."""
    if not e:
        return cur
    head = tuple(term for term in cur if term[0] >= e)
    if cur and len(head) == len(cur):
        return cur
    return add(head, power(e))


def size(a) -> int:
    return sum(c * (1 + size(e)) for e, c in a)


def show(a) -> str:
    if not a:
        return "0"
    out = []
    for e, c in a:
        if not e:
            out.append(str(c))
        else:
            base = "w" if e == ONE else "w^(" + show(e) + ")"
            out.append(base if c == 1 else base + "*" + str(c))
    return " + ".join(out)


@lru_cache(maxsize=None)
def all_of_size(n: int):
    """All ordinals of unary tree size exactly n (sorted)."""
    if n == 0:
        return (ZERO,)
    out = set()
    # leading block w^e * c of size c*(1+size(e)), rest smaller exponents
    for s in range(0, n):          # size of leading exponent e
        for e in all_of_size(s):
            unit = 1 + s
            c = 1
            while c * unit <= n:
                for rest in all_of_size(n - c * unit):
                    if not rest or rest[0][0] < e:
                        out.add(((e, c),) + rest)
                c += 1
    return tuple(sorted(out))


def universe(max_size: int):
    return tuple(sorted(a for n in range(max_size + 1) for a in all_of_size(n)))


def fundamental(a, n: int):
    """Qi's Definition 3.11:  (b + w^(g+1))[n] = b + w^g * n,  (b + w^g)[n] = b + w^(g[n])
    for limit g.  Defined for limit a."""
    e, c = a[-1]
    assert e, "limit ordinal required"
    beta = a[:-1] + (((e, c - 1),) if c > 1 else ())
    if e[-1][0] == ZERO:           # e is a successor: e = e' + 1
        e1 = e[:-1] + (((ZERO, e[-1][1] - 1),) if e[-1][1] > 1 else ())
        return add(beta, power(e1, n)) if n else beta
    return add(beta, power(fundamental(e, n)))
