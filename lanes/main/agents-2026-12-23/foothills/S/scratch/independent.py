"""Independence of the axioms for order, sums and w^x: for each axiom a structure in which it fails
and the others hold, tested on random points. Points: (list of (exponent, coefficient) with
exponents > 0, descending; finite part d), d in a structure D ('level 0').
  python3 independent.py [rounds]"""
import random, sys, functools
from fractions import Fraction as Q
R = random.Random(7)
def sgn(a): return (a > 0) - (a < 0)

class D:                       # the natural numbers
    zero, one = 0, 1
    def cmp(s, a, b): return sgn((a > b) - (a < b))
    def add(s, a, b): return a + b
    def sub(s, b, a): return b - a          # a + k = b
    def rnd(s): return R.randrange(4)

class Pairs(D):                # q*inf + n, q >= 0, (0,n) with n >= 0: positive part of Q x Z
    zero, one = (Q(0), 0), (Q(0), 1)
    def add(s, a, b): return (a[0] + b[0], a[1] + b[1])
    def sub(s, b, a): return (b[0] - a[0], b[1] - a[1])
    def rnd(s):
        q = R.choice([Q(0), Q(0), Q(1), Q(2), Q(1, 2), Q(3)])
        return (q, R.randrange(4) if q == 0 else R.randrange(-3, 4))

class OneInf(Pairs):           # inf + inf = inf
    def add(s, a, b): return (min(a[0] + b[0], Q(1)), a[1] + b[1])
    def sub(s, b, a): return (Q(0), b[1] - a[1]) if a[0] == b[0] else (b[0], b[1] - a[1])
    def rnd(s): return R.choice([(Q(0), R.randrange(4)), (Q(1), R.randrange(-3, 4))])

class Gaps(Pairs):             # a*inf + b, a, b >= 0: differences are missing
    def sub(s, b, a):
        k = (b[0] - a[0], b[1] - a[1])
        return k if k >= (0, 0) and k[1] >= 0 else None
    def rnd(s): return (Q(R.randrange(3)), R.randrange(4))

class Heis(D):                 # positive part of the Heisenberg group, centre last
    zero, one = (0, 0, 0), (0, 0, 1)
    def add(s, a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2] + a[0] * b[1])
    def sub(s, b, a): return (b[0] - a[0], b[1] - a[1], b[2] - a[2] - a[0] * (b[1] - a[1]))
    def rnd(s):
        while 1:
            x = tuple(R.randrange(-2, 3) for _ in range(3))
            if x >= s.zero: return x

class Model:
    """normal forms over D: ((e1,c1),...,(ek,ck)), d"""
    def __init__(m, D=D()):
        m.D = D; m.zero = ((), D.zero); m.e0 = m.e(m.zero)
    def cmp(m, x, y):
        for (e, c), (f, k) in zip(x[0], y[0]):
            r = m.cmp(e, f) or sgn(c - k)
            if r: return r
        return sgn(len(x[0]) - len(y[0])) or m.D.cmp(x[1], y[1])
    def add(m, x, y):
        if not y[0]: return (x[0], m.D.add(x[1], y[1]))
        e, c = y[0][0]
        hi = [t for t in x[0] if m.cmp(t[0], e) > 0]
        same = sum(t[1] for t in x[0] if m.cmp(t[0], e) == 0)
        return (tuple(hi) + ((e, c + same),) + y[0][1:], y[1])
    def pw(m, x): return ((), m.D.one) if m.cmp(x, m.zero) == 0 else (((x, 1),), m.D.zero)
    def e(m, x): return m.pw(x)
    def deg(m, x): return x[0][0][0] if x[0] else m.zero
    def leads(m, x): return [m.deg(x)]
    def sub(m, y, x):
        for i, (f, k) in enumerate(y[0]):
            if i >= len(x[0]): return (y[0][i:], y[1])
            e, c = x[0][i]
            if m.cmp(e, f): return (y[0][i:], y[1])
            if c != k: return (((f, k - c),) + y[0][i+1:], y[1])
        d = m.D.sub(y[1], x[1])
        return None if d is None else ((), d)
    def rnd(m, h=3):
        x = ((), m.D.rnd())
        for _ in range(R.randrange(3) if h else 0):
            x = m.add(m.e(m.rnd(h - 1)), x) if R.random() < .7 else m.add(x, m.e(m.rnd(h - 1)))
        return x

class Shuffle(Model):          # x (+) y = x + s(y) for y in D, x >= w; s keeps the order only
    def s(m, d, inv=False):
        q = d[0]
        return (q if q <= 1 else ((q + 1) / 2 if inv else 2 * q - 1), d[1])
    def add(m, x, y):
        return (x[0], m.D.add(x[1], m.s(y[1]))) if x[0] and not y[0] else super().add(x, y)
    def sub(m, y, x):
        k = super().sub(y, x)
        return ((), m.s(k[1], True)) if x[0] and not k[0] else k

class Plateau(Model):          # w^n becomes w^(n-1) for finite n >= 2
    def e(m, x): return m.pw(((), x[1] - 1) if not x[0] and x[1] >= 2 else x)
    def leads(m, x):
        d = m.deg(x)
        return [d, m.add(d, m.pw(m.zero))]

class Skip(Model):             # the exponent w is left out
    def g(m, x):
        w = ((((), 1), 1),)
        if x[0] and all(t[0] == ((), 1) and t[1] == 1 for t in x[0]) : return (x[0], x[1] + 1)
        return x
    def e(m, x): return m.pw(m.g(x))

class Nat:                     # the natural numbers with e(x) = x + 1
    zero, e0 = 0, 1
    def cmp(m, x, y): return sgn(x - y)
    def add(m, x, y): return x + y
    def e(m, x): return x + 1
    def sub(m, y, x): return y - x
    def leads(m, x): return [x - 1]
    def rnd(m): return R.randrange(9)

def self_cmp(m, x):             # E against x
    if x == 'E': return 0
    if not x[0]: return 1
    f, c = x[0][0]
    r = self_cmp(m, f)
    return r or (0 if c == 1 and len(x[0]) == 1 and x[1] == 0 else -1)

class Fixed(Model):            # one fixed point E = w^E above everything else
    E = 'E'
    def cmp(m, x, y):
        if y == 'E': return -self_cmp(m, x)
        if x == 'E': return self_cmp(m, y)
        return super().cmp(x, y)
    def e(m, x): return (((('E'), 1),), 0) if m.isE(x) else m.pw(x)
    def isE(m, x): return m.cmp('E', x) == 0
    def norm(m, d): return (((('E'), 1),), 0) if d == 'E' else d
    def leads(m, x): return [m.norm(m.deg(x))]
    def special(m):            # the fixed point E itself, E + 1, E + E, w^(E+1)
        E = m.norm('E')
        return [E, m.add(E, m.e0), m.add(E, E), m.e(m.add(E, m.e0))]
    def rnd(m, h=3):
        x = Model.rnd(m, h)
        return m.add((((('E'), 1),), 0), x) if R.random() < .3 else x

class Partial(Model):          # a last part b in Z that the order does not see: not linear
    # points (x, b); w^(x,b) = (w^x,b)
    def __init__(m):
        m.M = Model(); m.zero = (m.M.zero, 0); m.e0 = m.e(m.zero)
    def cmp(m, x, y):
        r = m.M.cmp(x[0], y[0])
        return r if r else (0 if x[1] == y[1] else None)
    def add(m, x, y):
        return (x[0], x[1] + y[1]) if y[0] == m.M.zero else (m.M.add(x[0], y[0]), y[1])
    def sub(m, y, x):
        k = m.M.sub(y[0], x[0])
        return (k, y[1]) if k != m.M.zero else (k, y[1] - x[1])
    def e(m, x):
        return (m.M.e(x[0]), x[1])
    def leads(m, x): return [(m.M.deg(x[0]), x[1])]
    def rnd(m): return (m.M.rnd(), R.randrange(-2, 3))

def test(m, rounds):
    bad = {}
    lt = lambda a, b: m.cmp(a, b) == -1
    le = lambda a, b: m.cmp(a, b) in (-1, 0)
    eq = lambda a, b: m.cmp(a, b) == 0
    A, e = m.add, m.e
    def fail(k, *w): bad.setdefault(k, w)
    pool = [m.rnd() for _ in range(60)]
    pool += [e(x) for x in pool[:25]] + [m.zero, m.e0, e(m.e0)]
    pool += [A(x, m.e0) for x in pool[:15]]
    if hasattr(m, 'special'): pool += m.special() * 4
    def pick():
        r = R.random()
        return R.choice(pool) if r < .8 else A(R.choice(pool), R.choice(pool))
    for _ in range(rounds):
        x, y, z, p = pick(), pick(), pick(), pick()
        if R.random() < .3: y = A(x, z)
        if R.random() < .3: x, y = [t for t in pool if True][R.randrange(5)], e(p)
        if m.cmp(x, y) is None: fail('linear', x, y)
        if not eq(A(A(x, y), z), A(x, A(y, z))): fail('assoc', x, y, z)
        if lt(y, z) and not lt(A(x, y), A(x, z)): fail('mono', x, y, z)
        if le(x, y):
            k = m.sub(y, x)
            if k is None or not eq(A(x, k), y): fail('diff', x, y)
        if lt(x, y) and not lt(e(x), e(y)): fail('e_lt', x, y)
        if lt(x, e(y)) and not eq(A(x, e(y)), e(y)): fail('absorb', x, y)
        if not lt(x, e(x)): fail('lt_e', x)
        if lt(m.zero, x) and not any(le(e(l), x) and lt(x, e(A(l, m.e0))) for l in m.leads(x)):
            fail('lead', x)
        q = R.choice([p, m.zero, m.e0]); b = e(A(q, m.e0))
        sm = [t for t in R.sample(pool, 12) if lt(t, b)]
        if len(sm) > 1 and not eq(A(A(sm[0], sm[1]), e(q)), A(A(sm[1], sm[0]), e(q))):
            fail('comm', sm[0], sm[1], q)
    return bad

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    for want, m in [('none', Model()), ('none', Model(Pairs())), ('linear', Partial()),
                    ('assoc', Shuffle(Pairs())), ('mono', Model(OneInf())), ('diff', Model(Gaps())),
                    ('e_lt', Plateau()), ('absorb', Nat()), ('lt_e', Fixed()), ('lead', Skip()),
                    ('comm', Model(Heis()))]:
        b = test(m, n)
        print(f'{type(m).__name__:9}{type(getattr(m, "D", None)).__name__:9} expected {want:7} failed', b if b else 'none')
