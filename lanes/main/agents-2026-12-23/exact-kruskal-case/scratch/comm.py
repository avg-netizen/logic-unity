# Tests for NOTE.md: terms over c, g, f, k_e and a commutative symbol h; h{x,y} goes to the canonical code with the SORTED sum of x and y.
import sys, random, itertools
sys.path.insert(0, '../../paper-read/scratch'); sys.dont_write_bytecode = True
from defs import *
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
W = om(ONE); TWO = ((), 2, ()); E = [ONE, W, om(TWO), om(W), om(add(W, ONE)), om(om(W))]
TE = [AX([], read(1, (0,) + tg(1, pw(e))))[3] for e in E]
mk = lambda P, Q, c: M(P, Q, [a for a, e in c], digits(len(c), 0, list(c)))
# terms: 'c', ('g',x), ('h',x,y), ('f',x,y,z), ('k',x,i) with i >= 1 an index in E
ch = lambda t: () if t == 'c' else t[1:2] if t[0] == 'k' else t[1:]
size = memo(lambda t: 1 + sum(map(size, ch(t))))
@memo
def le(s, t, com=True):                       # the embedding; com: the two places of h may be exchanged
    if s == 'c': return True
    if t == 'c': return False
    if any(le(s, x, com) for x in ch(t)): return True
    if s[0] != t[0]: return False
    a, b = ch(s), ch(t)
    if s[0] == 'k' and not emb(TE[s[2]], TE[t[2]]): return False
    return all(le(x, y, com) for x, y in zip(a, b)) or (com and s[0] == 'h' and le(a[0], b[1], com) and le(a[1], b[0], com))
@memo
def G(t):
    if t == 'c': return M(S, S, [], [])
    if t[0] == 'g': return R(G(t[1]))
    if t[0] == 'f': return mk(G(t[1]), G(t[2]), [(G(t[3]), ONE)])
    if t[0] == 'k': return mk(S, S, [(G(t[1]), E[t[2]])])
    a, b = G(t[1]), G(t[2])
    if cmpE(ev(a, 0), ev(b, 0)) < 0: a, b = b, a
    return mk(S, S, [(a, O), (b, O)])
T = memo(lambda t: sh(G(t)))
def rt(n, sy):
    if n <= 1: return 'c'
    s = random.choice(sy)
    if s in 'gk': return (s, rt(n - 1, sy)) + ((random.randrange(1, len(E)),) if s == 'k' else ())
    k = 3 if s == 'f' else 2; c = [0] * k
    for _ in range(n - 1): c[random.randrange(k)] += 1
    return (s,) + tuple(rt(m, sy) for m in c)
def norm(t):                                  # one form for each term up to exchange
    if t == 'c': return t
    if t[0] == 'k': return ('k', norm(t[1]), t[2])
    a = [norm(x) for x in t[1:]]
    return (t[0],) + tuple(sorted(a, key=repr) if t[0] == 'h' else a)
@memo
def allt(n):                                  # all terms of size n over c, g, h, f, up to exchange
    if n == 1: return ['c']
    r = [('g', x) for x in allt(n - 1)]
    r += [('h', x, y) for i in range(1, n - 1) for x in allt(i) for y in allt(n - 1 - i) if (i, repr(x)) <= (n - 1 - i, repr(y))]
    r += [('f', x, y, z) for i in range(1, n) for j in range(1, n - 1 - i) for x in allt(i) for y in allt(j) for z in allt(n - 1 - i - j)]
    return r
if __name__ == '__main__':
    A = [t for n in range(1, 7) for t in allt(n)]
    print('all terms of size <= 6 over c,g,h,f:', len(A), 'canonical', sum(canon(G(t)) == G(t) and legal(G(t)) for t in A), 'different codes', len({G(t) for t in A}))
    pos = bad = 0; miss = []
    for s in A:
        for t in A:
            e = emb(T(s), T(t)); l = le(s, t)
            pos += e; bad += e and not l
            if l and not e: miss.append((size(s) + size(t), s, t))
    print('all pairs: covered', pos, 'false', bad, 'embedded with exchange but not covered', len(miss), min(miss, key=lambda m: (m[0], repr(m))) if miss else None)
    P = [t for t in A if len(prt(G(t))) < 700][:60]
    print('tapes: parse(print) gives the same tape and tree', sum((lambda U: (lambda q: q is not None and prt(q) == U and sh(q) == T(t))(parse(U)))(prt(G(t))) for t in P), 'of', len(P))
    for sy, N in (('ghf', 9), ('ghfk', 10), ('hhgf', 12)):
        X = sorted({norm(rt(random.randint(1, N), sy)) for _ in range(6000)}, key=repr); pos = bad = mis = 0; first = None
        for _ in range(400000):
            s, t = random.choice(X), random.choice(X)
            if size(s) > size(t): s, t = t, s
            e = emb(T(s), T(t)); pos += e
            if e and not le(s, t): bad += 1
            if not e and le(s, t): mis += 1
        print('random', sy, 'terms', len(X), 'canonical', sum(canon(G(t)) == G(t) for t in X), 'covered', pos, 'false', bad, 'not covered though embedded with exchange', mis)
    # built pairs: parts of s hidden inside the arguments of t, exchanged and nested
    Y = [t for n in range(1, 5) for t in allt(n)]; pos = bad = 0
    for x, y in itertools.product(Y, Y):
        u = ('h', x, y)
        for v in (('h', ('h', 'c', y), ('h', x, 'c')), ('h', ('f', x, y, 'c'), 'c'), ('h', ('f', x, y, 'c'), ('g', x)), ('f', x, y, ('h', x, 'c')), ('h', ('f', 'c', x, y), ('h', y, y)), ('f', ('h', x, 'c'), y, ('h', 'c', y)), ('g', ('h', ('g', x), ('g', y)))):
            e = emb(T(u), T(v)); pos += e; bad += e and not le(u, v)
    print('built pairs: covered', pos, 'false', bad)
