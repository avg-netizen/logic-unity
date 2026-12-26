# NOTE-12.md, section 3: each word b_1 ... b_{L-1} is shown by a chain x_1 < ... < x_L, x_{i+1} = x_i + w^e_{i+1}, e_i = w^e_{i+1} + b_i, e_L = 0:
# x_i reaches exactly b_i points further than x_{i+1}, and the points <= x_L that reach x_L are x_1, ..., x_L. Ordinals < eps_0: tuples of exponents, decreasing.
import itertools
Z = ()
def cmp(a, b):
    for x, y in zip(a, b):
        c = cmp(x, y)
        if c: return c
    return (len(a) > len(b)) - (len(a) < len(b))
def add(a, b):
    if not b: return a
    return tuple(x for x in a if cmp(x, b[0]) >= 0) + b
def rho(a):
    r = Z
    for l in a: r = add(add(add(r, (l,)), rho(l)), Z)
    return r
ONE = (Z,)
def nat(n): return ONE * n
def reach(x): return add(x, rho(x[-1]))          # greatest point that x reaches
bad = tot = 0
for L in range(2, 6):
    for w in itertools.product(range(3), repeat=L - 1):
        e = [Z]
        for b in reversed(w): e.insert(0, add((e[0],), nat(b)))
        xs = [(e[0],)]
        for i in range(1, L): xs.append(add(xs[-1], (e[i],)))
        tot += 1
        ok = all(cmp(reach(xs[i]), add(reach(xs[i + 1]), nat(w[i]))) == 0 for i in range(L - 1))
        ok &= all(cmp(xs[i], xs[i + 1]) < 0 for i in range(L - 1)) and all(cmp(xs[-1], reach(x)) <= 0 for x in xs)
        bad += not ok
print("words", tot, "bad", bad)
