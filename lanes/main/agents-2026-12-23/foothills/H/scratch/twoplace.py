"""Test of the map nu of NOTE section 21 for sums and phi(a, x) with levels as arguments.
('g', i) is Gamma_i; ('v', a, b) = phi_a(b) with a, b < phi_a(b). Ordinals: tuples of
(indecomposable, coefficient), highest first."""
import random
from functools import cmp_to_key, lru_cache
random.seed(5)
of = lambda p: ((p, 1),)
ONE = of(('v', (), ()))
lead_only = lambda x: len(x) == 1 and x[0][1] == 1
is_g = lambda x: lead_only(x) and x[0][0][0] == 'g'
def phi(a, x):
    if x == () and is_g(a): return a
    if lead_only(x):
        p = x[0][0]
        if (cmp(a, of(p)) < 0) if p[0] == 'g' else (cmp(a, p[1]) < 0): return x
    return of(('v', a, x))
@lru_cache(None)
def cmpi(p, q):
    if p == q: return 0
    if p[0] == 'g' and q[0] == 'g': return -1 if p[1] < q[1] else 1
    if q[0] == 'g': return -1 if cmp(p[1], of(q)) < 0 and cmp(p[2], of(q)) < 0 else 1
    if p[0] == 'g': return -cmpi(q, p)
    k = cmp(p[1], q[1])
    if k == 0: return cmp(p[2], q[2])
    if k < 0: return cmp(p[2], of(q))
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
G = lambda i: of(('g', i))
def rnd(d):
    if d == 0 or random.random() < .25: return random.choice([(), ONE, G(random.randint(0, 3)), G(random.randint(0, 3))])
    x = ()
    for _ in range(random.randint(1, 2)): x = add(x, phi(rnd(d-1), rnd(d-1)))
    return x
def parts(x, W):
    for p, _ in x:
        for b in ((p[1], p[2]) if p[0] == 'v' else (of(p),)):
            if b not in W: W.add(b); parts(b, W)
bad = tests = hidden = least = 0
for run in range(2000):
    L = [rnd(2) for _ in range(5)]
    if run % 2: L = [x for x in L if x] or [G(1)]
    if run % 4 == 1: L = [x for x in L if cmp(x, G(0)) >= 0] + [G(0)]
    F = set(L) | {add(random.choice(L), random.choice(L)) for _ in range(3)} | {phi(random.choice(L), random.choice(L)) for _ in range(5)}
    m = min(F, key=key)
    W = set(F)
    for x in F: parts(x, W)
    W = sorted(W, key=key); nu = {}; j = 0; top = None
    for w in W:
        if is_g(w):
            if w in F and w != m: v = G(j); j += 1
            else:
                v = phi(add(top, ONE) if top is not None else ONE, ())
                if w in F: least += 1
                else: hidden += 1
        else:
            v = ()
            for p, c in w:
                q = nu[of(p)] if p[0] == 'g' else phi(nu[p[1]], nu[p[2]])
                v += ((q[0][0], c),)
        nu[w] = v; top = v
    for a, b in zip(W, W[1:]):
        tests += 1
        if cmp(nu[a], nu[b]) >= 0: bad += 1
    for x in F:
        for y in F:
            p, q, s, t = phi(x, y), phi(nu[x], nu[y]), add(x, y), add(nu[x], nu[y])
            for z in F:
                tests += 2
                if (s == z) != (t == nu[z]): bad += 1
                if (p == z) != (q == nu[z]): bad += 1
print(tests, "tests,", hidden, "hidden and", least, "least strongly critical numbers,", bad, "bad")
