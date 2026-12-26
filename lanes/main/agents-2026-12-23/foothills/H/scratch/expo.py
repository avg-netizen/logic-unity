"""Test of the map nu of NOTE section 10: finite sets of ordinals below eps_omega go into eps_k,
k = number of epsilon numbers in the set; order, exact sums and exact graph of w^x are kept.
An ordinal is ('e', i) for eps_i or a tuple of (exponent, coefficient), highest first."""
import random
from functools import cmp_to_key
random.seed(3)
is_e = lambda x: len(x) == 2 and x[0] == 'e'
terms = lambda x: ((x, 1),) if is_e(x) else x
def mk(ts):
    ts = tuple(ts)
    return ts[0][0] if len(ts) == 1 and ts[0][1] == 1 and is_e(ts[0][0]) else ts
def cmp(x, y):
    if x == y: return 0
    if is_e(x) and is_e(y): return -1 if x[1] < y[1] else 1
    for (e, c), (f, d) in zip(terms(x), terms(y)):
        k = cmp(e, f)
        if k: return k
        if c != d: return -1 if c < d else 1
    return -1 if len(terms(x)) < len(terms(y)) else 1
key = cmp_to_key(cmp)
def add(x, y):
    if y == (): return x
    f, d = terms(y)[0]
    out = []
    for e, c in terms(x):
        k = cmp(e, f)
        if k > 0: out.append((e, c))
        elif k == 0: return mk(out + [(f, c+d)] + list(terms(y)[1:]))
        else: break
    return mk(out + list(terms(y)))
def power(x): return mk([(x, 1)])
def rnd(depth):
    if depth == 0 or random.random() < .25:
        return random.choice([(), power(()), ('e', random.randint(0, 4)), ('e', random.randint(0, 4))])
    x = ()
    for _ in range(random.randint(1, 3)): x = add(x, power(rnd(depth-1)))
    return x
def exps(x, acc):
    if is_e(x): return
    for e, _ in x:
        acc.add(e); exps(e, acc)
bad = tests = 0; hidden = 0
for _ in range(1500):
    F = {rnd(3) for _ in range(5)}
    L = list(F)
    F |= {add(random.choice(L), random.choice(L)) for _ in range(3)} | {power(random.choice(L)) for _ in range(2)}
    F = sorted(F, key=key)
    W = set(F)
    for x in F: exps(x, W)
    W = sorted(W, key=key)
    nu = {}; j = 0; top = None
    for w in W:
        if is_e(w):
            if w in F: v = ('e', j); j += 1
            else: v = add(top, power(())) if top is not None else (); hidden += 1
        else: v = mk((nu[e], c) for e, c in w)
        nu[w] = v; top = v
    for a, b in zip(W, W[1:]):
        tests += 1
        if cmp(nu[a], nu[b]) >= 0: bad += 1; print("order", a, b)
    for x in F:
        for y in F:
            if (power(x) == y) != (power(nu[x]) == nu[y]): bad += 1; print("power", x, y)
            s, t = add(x, y), add(nu[x], nu[y])
            for z in F:
                tests += 1
                if (s == z) != (t == nu[z]): bad += 1; print("sum", x, y, z)
print(tests, "tests,", hidden, "hidden epsilon numbers,", bad, "bad")
