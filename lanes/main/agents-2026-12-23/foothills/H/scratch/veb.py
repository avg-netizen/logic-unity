"""Test of the map nu of NOTE section 14 for sums and the Veblen functions 0, 1, 2.
Indecomposables: ('e', i), the i-th common fixed point; ('v', a, b) = phi_a(b) with b < phi_a(b).
An ordinal is a tuple of (indecomposable, coefficient), highest first."""
import random
from functools import cmp_to_key, lru_cache
random.seed(4)
LEV = 3
of = lambda p: ((p, 1),)
def lead_only(x): return len(x) == 1 and x[0][1] == 1
def fixed(a, x):  # phi_a(x) = x
    return lead_only(x) and (x[0][0][0] == 'e' or x[0][0][1] > a)
def phi(a, x): return x if fixed(a, x) else of(('v', a, x))
@lru_cache(None)
def cmpi(p, q):
    if p == q: return 0
    if p[0] == 'e' and q[0] == 'e': return -1 if p[1] < q[1] else 1
    if q[0] == 'e': return cmp(p[2], of(q)) or 0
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
key = cmp_to_key(cmp)
def add(x, y):
    if not y: return x
    out = []
    for e, c in x:
        k = cmpi(e, y[0][0])
        if k > 0: out.append((e, c))
        elif k == 0: return tuple(out) + ((e, c + y[0][1]),) + y[1:]
        else: break
    return tuple(out) + y
def rnd(d):
    if d == 0 or random.random() < .2:
        return random.choice([(), of(('v', 0, ())), of(('e', random.randint(0, 3))), of(('e', random.randint(0, 3)))])
    x = ()
    for _ in range(random.randint(1, 2)): x = add(x, phi(random.randrange(LEV), rnd(d-1)))
    return x
def args(x, W):
    for p, _ in x:
        b = p[2] if p[0] == 'v' else of(p)
        if b not in W: W.add(b); args(b, W)
bad = tests = hidden = 0
for _ in range(1500):
    L = [rnd(3) for _ in range(5)]
    F = set(L) | {add(random.choice(L), random.choice(L)) for _ in range(3)} | {phi(random.randrange(LEV), random.choice(L)) for _ in range(4)}
    W = set(F)
    for x in F: args(x, W)
    W = sorted(W, key=key); nu = {}; j = 0; top = None
    for w in W:
        if lead_only(w) and w[0][0][0] == 'e':
            if w in F: v = of(('e', j)); j += 1
            else: v = add(top, of(('v', 0, ()))) if top is not None else (); hidden += 1
        else:
            v = ()
            for p, c in w:
                q = phi(LEV-1, nu[of(p)]) if p[0] == 'e' else phi(p[1], nu[p[2]])
                v += ((q[0][0], c),)
        nu[w] = v; top = v
    for a, b in zip(W, W[1:]):
        tests += 1
        if cmp(nu[a], nu[b]) >= 0: bad += 1
    for x in F:
        for y in F:
            for a in range(LEV):
                tests += 1
                if (phi(a, x) == y) != (phi(a, nu[x]) == nu[y]): bad += 1
            s, t = add(x, y), add(nu[x], nu[y])
            for z in F:
                tests += 1
                if (s == z) != (t == nu[z]): bad += 1
print(tests, "tests,", hidden, "hidden common fixed points,", bad, "bad")
