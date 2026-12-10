"""Finite relative Veblen levels V_n(a,b) = veblenWith f_n a b, and the common-fixed-point enumerator Λ.
A sum is a tuple of principal terms (level,index,argument). A term (-1, (), b) denotes the b-th common fixed point of the finite scales. Operations used here stay in the sums over these constructors."""
from functools import lru_cache

ZERO = ()
BOUND_HEAD = (-1, (), ())
BOUND = (BOUND_HEAD,)


@lru_cache(maxsize=None)
def cmp(x, y):
    for s, t in zip(x, y):
        c = cmp_head(s, t)
        if c:
            return c
    return (len(x) > len(y)) - (len(x) < len(y))


@lru_cache(maxsize=None)
def cmp_head(s, t):
    if s == t:
        return 0
    n, a, b = s
    k, c, d = t
    if n == k:
        r = cmp(a, c)
        if r == 0:
            return cmp(b, d)
        return cmp(b, (t,)) if r < 0 else -cmp(d, (s,))
    if n == -1 or (k != -1 and n > k):
        return -cmp_head(t, s)
    # t is a diagonal fixed point of level n.
    r = cmp(a, (t,))
    if r < 0:
        return cmp(b, (t,))
    return 1 if r > 0 or b else 0


def phi(n, a, b):
    if n and not a:
        return phi(n-1, b, ZERO)
    term = (n, a, b)
    for x in (a, b):
        if len(x) == 1 and cmp_head(term, x[0]) == 0:
            return x
    return (term,)


ONE = phi(0, ZERO, ZERO)
OMEGA = phi(0, ZERO, ONE)


def add(x, y):
    if not y:
        return x
    return tuple(t for t in x if cmp_head(t, y[0]) >= 0) + y


def power(x):
    return phi(0, ZERO, x)


def minus_left_one(x):
    return x[1:] if x and x[0] == ONE[0] else x


def index(n, a, x):
    """Index of the first value of V_n(a,.) strictly above x (a>0 when n>0)."""
    if not x:
        return ZERO
    h = x[0]
    k, c, d = h
    if k == n:
        r = cmp(c, a)
        if r < 0:
            return index(n, a, d)
        if r == 0:
            return add(d, ONE)
        return add((h,), ONE)
    if k == -1 or k > n:
        r = cmp(a, (h,))
        return add((h,), ONE) if r < 0 else ONE if r == 0 else ZERO
    ci, di = index(n, a, c), index(n, a, d)
    return ci if cmp(ci, di) >= 0 else di


def lambda_index(x):
    """Least b with x < Λ_b. Each Λ_b is fixed by every finite diagonal."""
    if not x:
        return ZERO
    k, a, b = x[0]
    if k == -1:
        return add(b, ONE)
    ai, bi = lambda_index(a), lambda_index(b)
    return ai if cmp(ai, bi) >= 0 else bi


def lambda_at(b):
    return ((-1, ZERO, b),)


def pretty(x):
    def atom(h):
        n, a, b = h
        if n == -1:
            return 'Lambda' if not b else 'Lambda(' + pretty(b) + ')'
        if h == ONE[0]:
            return '1'
        if not a and not n:
            return 'w^(' + pretty(b) + ')'
        return f'V{n}({pretty(a)},{pretty(b)})'
    return '+'.join(map(atom, x)) or '0'
