"""Below eps_0: K point w^mu, mu = theta + w^c, reaches c further. Test (A) for losses x + n, n finite: structure of (y, w) by words.
A bare stretch is 'B'; a point of loss x+c is a letter c.  Exponents mu < w^(N+1) as tuples (coefficients of w^N .. w^1); every mu a nonzero limit.
Value of (y, w) = the sequence of K points between, with the reach of each; compared by finite types of the word (monoid of order words, EF depth)."""
import itertools, functools
# regular expressions for omega-words: bracket algebra computed in random finite 'omega-monoids' built from finite automata acting on states with limits
import random
random.seed(5)
def ideal_run(M, omega, one, m0, r, n):
    m, out = m0, [m0]
    for i in range(n):
        m = omega(M(m, r(i))); out.append(m)
    return out
# finite algebra of types: words over ordinals < w^w read by a deterministic automaton with limit transitions: element = map q -> (q', set of states visited)
def algebra(Q, delta, lim):
    def mul(a, b): return tuple((b[a[q][0]][0], a[q][1] | b[a[q][0]][1]) for q in range(Q))
    def om(a):
        res = []
        for q in range(Q):
            seen, path, p, vis = {}, [], q, frozenset()
            while p not in seen: seen[p] = len(path); path.append((p, a[p][1])); vis |= a[p][1]; p = a[p][0]
            inf = frozenset().union(*[s for _, s in path[seen[p]:]])
            t = lim[inf]; res.append((t, vis | {t}))
        return tuple(res)
    return mul, om
class L(dict):
    def __init__(s, Q): s.Q = Q
    def __missing__(s, k): s[k] = random.randrange(s.Q); return s[k]
bad = tot = 0
for trial in range(4000):
    Q = random.choice([2, 3, 4]); lim = L(Q); mul, om = algebra(Q, None, lim)
    letter = {}
    def R(c):       # a point that reaches c further: letter depending on c only up to c >= 3 (finite type of the bare c)
        k = min(c, 3)
        if k not in letter:
            letter[k] = tuple((lambda t: (t, frozenset([t])))(random.randrange(Q)) for _ in range(Q))
        return letter[k]
    b = R(0)
    for _ in range(12): b = om(b)
    # T: constant from some power on
    if om(b) != b: continue        # limit at a state set: period possible only through faulty law
    # m[c] = type of (y, <x+c,y>)
    m = {1: b}
    for c in range(1, 14): m[c + 1] = om(mul(m[c], R(c)))
    tot += 1
    # constant before the limit w (loss x + w) and absorption u.m = m for u with several tops, tops in any admissible order
    if len({m[c] for c in range(9, 14)}) != 1: bad += 1; print("not constant"); continue
    mm = m[13]
    for _ in range(6):
        u = None
        for _ in range(random.randint(1, 5)):
            c = random.randint(1, 12); p = mul(m[c], R(c)); u = p if u is None else mul(u, p)
        if mul(u, mm) != mm: bad += 1; print("absorption fails"); break
print("algebras", tot, "failures", bad)
