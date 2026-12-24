# The map Q of section 10 of finite-paper/PROOF.md on all sorted expressions, terms without an atom included (Lean has only terms with an atom).
# Tested: the four statements of 10.5 for i <= j, and 10.6 for random sources, legal or not. Definitions: finite-paper/scratch/text.py.
import sys, os, random, itertools, functools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../finite-paper/scratch'))
sys.setrecursionlimit(100000)
from text import cmp, tcmp, scmp, ncmp, at, legal, ONE
memo = functools.lru_cache(None)
C = ('c',); g = lambda x: ('g', x); f = lambda x, y, z: ('f', x, y, z)
@memo
def le(s, t):
    if s == C: return True
    if t == C: return False
    return any(le(s, x) for x in t[1:]) or s[0] == t[0] and all(le(x, y) for x, y in zip(s[1:], t[1:]))
@memo
def N(k): return C if k == 0 else f(N(k-1), C, C)
@memo
def E(a): return C if a is None else f(N(a[1]-1), E(a[0]), E(a[2]))
def make(rel=True, none=C):
    @memo
    def Q(i, u):
        if u is None: return none
        if u == 's': return g(C)
        x = f(Q(u[0], u[1]), Q(u[0], u[2]), Sm(u[0], u[3]))
        for _ in range(u[0]-i if rel else u[0]): x = g(x)
        return x
    @memo
    def Sm(i, s): return C if not s else f(Q(i, s[0][0]), E(s[0][1]), Sm(i, s[1:]))
    return Q, Sm
Q, Sm = make()
srt = lambda x: all(tcmp(x[i], x[i+1]) >= 0 for i in range(len(x)-1))
NOT = [None, ONE, (None, 2, None), (ONE, 1, None), (ONE, 1, ONE), (ONE, 2, None), ((ONE, 1, None), 1, None)]
if __name__ == '__main__':
    r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    key = functools.cmp_to_key(tcmp)
    def expr(n, d):
        if d == 0 or r.random() < .2: return 's'
        m = n + r.choice([0, 0, 0, 1, 1, 2])
        return (m, expr(m, d-1), expr(m, d-1), summ(m, d-1))
    def summ(m, d): return tuple(sorted(((None if r.random() < .4 else expr(m, d), r.choice(NOT)) for _ in range(r.choice([0, 1, 1, 2, 3]))), key=key, reverse=True))
    st = lambda u: 99 if u == 's' else u[0]
    def ss(s): return min([st(o) for o, _ in s if o is not None] + [99])
    U = list({expr(r.randrange(2), r.choice([1, 2, 2, 3])) for _ in range(2500)})[:900]
    S = list({summ(r.randrange(2), r.choice([0, 1, 1, 2])) for _ in range(2500)})[:900]
    assert all(srt(s) for s in S)
    def run(Q, Sm):
        c = {}
        def rec(k, ok): a = c.setdefault(k, [0, 0]); a[0] += 1; a[1] += not ok
        for i, j in ((0, 0), (0, 1), (1, 1)):
            QU = [(u, Q(i, u)) for u in U if st(u) >= i]; SS = [(s, Sm(i, s)) for s in S if ss(s) >= i]
            for v in U:
                if st(v) < j: continue
                t = Q(j, v)
                for u, x in QU:
                    if le(x, t): rec('A', cmp(u, v) <= 0)
                for s, x in SS:
                    if le(x, t): rec('C', scmp(s, ((v, None),)) <= 0)
            for v in S:
                if ss(v) < j: continue
                t = Sm(j, v)
                for u, x in QU:
                    if le(x, t): rec('B', v != () and v[0][0] is not None and cmp(u, v[0][0]) <= 0)
                for s, x in SS:
                    if le(x, t): rec('D', scmp(s, v) <= 0)
        return c
    print('expressions', len(U), 'sums', len(S), '[embedded, false]:', run(Q, Sm), flush=True)
    print('control, absolute stages:', run(*make(rel=False)), flush=True)
    print('control, no atom written g c:', run(*make(none=g(C))), flush=True)
    def src(d):
        if d == 0 or r.random() < .15: return 's'
        if r.random() < .2: return ('r', src(d-1))
        K = tuple(src(d-1) for _ in range(r.randrange(3)))
        return ('m', src(d-1), src(d-1), K, tuple(r.randrange(len(K)+k+2) for k in range(r.randrange(5))))
    P = list({src(r.choice([1, 2, 2, 3])) for _ in range(6000)})[:2500]
    V = [(at(p, 0), Q(0, at(p, 0))) for p in P]; a = b = 0
    for u, x in V:
        for v, y in V:
            if le(x, y): a += 1; b += cmp(u, v) > 0
    print('sources', len(P), 'of them not legal', sum(not legal(p) for p in P), 'embedded, false:', a, b)
