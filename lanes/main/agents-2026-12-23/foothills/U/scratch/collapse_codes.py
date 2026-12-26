# Reading of H3 (region U, lane F): does the translation of L/NOTE-3.md, section 2 (notations with 0, +, theta_i, i < n -> terms Tt of
# RoadFoothillBaseTower) keep the order? Notations are compared by Lemma 2.26 of Wilken, arXiv 1710.01870; codes by `Lt`.
# usage: collapse_codes.py n size count seed
import sys, random
from functools import lru_cache
sys.setrecursionlimit(100000)
n, size, count, seed = map(int, sys.argv[1:5]); random.seed(seed)
W = ('W',)                                   # Omega_n; principal terms: W or ('t', i, a), a = falling tuple of principal terms
lev = lambda p: n if p == W else p[1]
@lru_cache(None)
def P(i, a):                                 # components of level i
    r = set()
    for p in a:
        if lev(p) == i and p != W: r.add(p)
        elif lev(p) > i and p != W: r |= P(i, p[2])
    return frozenset(r)
@lru_cache(None)
def lt(p, q):
    if p == q: return False
    if lev(p) != lev(q): return lev(p) < lev(q)
    i, a, c = p[1], p[2], q[2]
    return (slt(a, c) and all(lt(x, q) for x in P(i, a))) or any(p == y or lt(p, y) for y in P(i, c))
def slt(a, c):
    for x, y in zip(a, c):
        if x != y: return lt(x, y)
    return len(a) < len(c)
def add(a, b): return b if not a else a if not b else tuple(x for x in a if not lt(x, b[0])) + b
Om = lambda i: W if i == n else ('t', i, ())
@lru_cache(None)
def code(x):                                 # x a sum
    if x == (): return ('om', 0)
    l = lev(x[0])
    if len(x) == 1:
        if x[0] == W: return ('om', n)
        if l >= 1 and x[0][2] == (): return ('om', l)
        return ('th', l, arg(add((Om(l+1), Om(l+1)), x[0][2]), l + 1))
    if l == n: return ('cons', tuple(code((p,)) for p in x))
    return ('th', l, arg(add((Om(l+1),), x), l + 1))
def arg(y, l):
    return ('cons', tuple(code((p,)) for p in y)) if l == n else code(y)
@lru_cache(None)
def Par(k, t):
    if t[0] == 'om': return frozenset([t]) if t[1] < k else frozenset()
    if t[0] == 'cons': return frozenset().union(*[Par(k, e) for e in t[1]])
    return frozenset([t]) if t[1] < k else Par(k, t[2])
@lru_cache(None)
def Lt(s, t):
    if s == t: return False
    a, b = s[0], t[0]
    if b == 'cons':
        if a != 'cons': return True
        for x, y in zip(s[1], t[1]):
            if x != y:
                j = s[1].index(x) if False else next(k for k in range(len(s[1])) if s[1][k] != t[1][k])
                return Lt(x, y) and all(Lt(e, y) for e in s[1][j+1:])
        return len(s[1]) < len(t[1])
    if a == 'cons': return False
    if a == 'om': return s[1] < t[1] if b == 'om' else s[1] <= t[1]
    if b == 'om': return s[1] < t[1]
    if s[1] != t[1]: return s[1] < t[1]
    i = s[1]
    return (Lt(s[2], t[2]) and all(Lt(c, t) for c in Par(i+1, s[2]))) or any(c == s or Lt(s, c) for c in Par(i+1, t[2]))
def rnd(l, k):                               # random sum with components of level <= l
    r = ()
    while k > 0 and random.random() < 0.8:
        i = random.randint(0, l); m = random.randint(0, k - 1)
        r = add(r, (W,) if i == n else (('t', i, rnd(i + 1, m)),)); k -= m + 1
    return r
from collections import Counter
bad = 0; c = Counter()
T = list({rnd(0, size) for _ in range(count)})
for _ in range(20 * count):
    a, b = random.choice(T), random.choice(T)
    if a == b: continue
    if slt(b, a): a, b = b, a
    if not slt(a, b): c['not comparable'] += 1; continue
    c['pairs'] += 1
    if not Lt(code(a), code(b)) or Lt(code(b), code(a)):
        bad += 1
        if bad < 4: print('BAD', a, b)
print('n', n, 'terms', len(T), dict(c), 'bad', bad)
