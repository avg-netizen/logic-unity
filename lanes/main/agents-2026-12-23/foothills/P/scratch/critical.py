"""NOTE section 8: for fixed x, y and a common fixed point w that runs through all of them, the sign
of t(x,y,w) against t'(x,y,w) changes a number of times that depends on t, t' only, not on the
size of x and y. Exact computation with normal forms (sums, phi_0, phi_1, fixed points e_i)."""
import random
from functools import cmp_to_key, lru_cache
random.seed(6)
LEV = 2
of = lambda p: ((p, 1),)
lead_only = lambda x: len(x) == 1 and x[0][1] == 1
def fixed(a, x): return lead_only(x) and (x[0][0][0] == 'e' or x[0][0][1] > a)
def phi(a, x): return x if fixed(a, x) else of(('v', a, x))
@lru_cache(None)
def cmpi(p, q):
    if p == q: return 0
    if p[0] == 'e' and q[0] == 'e': return -1 if p[1] < q[1] else 1
    if q[0] == 'e': return cmp(p[2], of(q))
    if p[0] == 'e': return -cmpi(q, p)
    if p[1] == q[1]: return cmp(p[2], q[2])
    if p[1] < q[1]: return cmp(p[2], of(q))
    return cmp(of(p), q[2])
@lru_cache(None)
def cmp(x, y):
    if x == y: return 0
    for (e, c), (f, d) in zip(x, y):
        k = cmpi(e, f)
        if k: return k
        if c != d: return -1 if c < d else 1
    return -1 if len(x) < len(y) else 1
def add(x, y):
    if not y: return x
    out = []
    for e, c in x:
        k = cmpi(e, y[0][0])
        if k > 0: out.append((e, c))
        elif k == 0: return tuple(out) + ((e, c + y[0][1]),) + y[1:]
        else: break
    return tuple(out) + y
E = lambda i: of(('e', i))
def row(M, share=()):
    """a long sum: one or two entries for each even fixed point, highest first"""
    x = share
    top = min([p[1] for p, _ in share if p[0] == 'e'] + [2*M+2])
    for i in range(2*M, -1, -2):
        if i >= top: continue
        r = random.random()
        if r < .3: x = add(x, phi(random.randrange(LEV), add(E(i), of(('v', 0, ())))))
        if r < .8:
            for _ in range(random.randint(1, 2)): x = add(x, E(i))
    return x
def wrap(x): return random.choice([x, phi(0, x), phi(1, x), add(phi(0, x), x)])
def term(d):
    if d == 0: return random.choice(['x', 'y', 'w', 'w'])
    r = random.random()
    if r < .6: return ('+', term(d-1), term(d-1))
    return ('f', random.randrange(LEV), term(d-1))
def ev(t, s):
    if isinstance(t, str): return s[t]
    if t[0] == '+': return add(ev(t[1], s), ev(t[2], s))
    return phi(t[1], ev(t[2], s))
pairs = [(term(random.randint(1, 3)), term(random.randint(1, 3))) for _ in range(250)]
worst = {}
for M in (2, 4, 8, 16):
    best = [0]*len(pairs)
    for rep in range(25):
        x = row(M); cut = random.randrange(len(x)+1)
        y = random.choice([row(M), row(M, x[:cut])])
        x, y = wrap(x), wrap(y)
        for j, (t, u) in enumerate(pairs):
            signs = [cmp(ev(t, s), ev(u, s)) for s in ({'x': x, 'y': y, 'w': E(i)} for i in range(2*M+3))]
            ch = sum(a != b for a, b in zip(signs, signs[1:]))
            best[j] = max(best[j], ch)
    worst[M] = best
    print("fixed points in x and y up to", M+1, "| most sign changes over all pairs of terms:", max(best), "| sum over pairs:", sum(best))
print("pairs of terms whose number of changes grows from 8 to 16:", sum(a < b for a, b in zip(worst[8], worst[16])))
# the pairs that grew: sampled again, 3000 draws for each size
for j, (a, b) in enumerate(zip(worst[8], worst[16])):
    if a < b:
        t, u = pairs[j]
        print(t, u)
        for M in (2, 4, 8, 16):
            best = 0
            for rep in range(3000):
                x = row(M); cut = random.randrange(len(x)+1)
                y = random.choice([row(M), row(M, x[:cut])]); x, y = wrap(x), wrap(y)
                s = [cmp(ev(t, q), ev(u, q)) for q in ({'x': x, 'y': y, 'w': E(i)} for i in range(2*M+3))]
                best = max(best, sum(a != b for a, b in zip(s, s[1:])))
            print("  size", M, "most changes", best)
