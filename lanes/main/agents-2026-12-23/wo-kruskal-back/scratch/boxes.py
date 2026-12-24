# Second, simpler form of the map: no images of terms, only sets of terms described by names.
# Name W: a pair (gs, fs); gs a tuple of places, fs a tuple of triples of places; a place is None (free) or a name.
# S(W): c; g x with x in the place of some box g[p]; f x y z likewise.  A free place means: in S(W) again.
import random, sys
from functools import lru_cache
from reify import le, cmp, srt, lift, printable, dep, rnd, g, f, C
W0 = ((None,), ((None, None, None),))
pl = lambda W, p: W if p is None else p
@lru_cache(None)
def mem(t, W):
    if t == C: return True
    if t[0] == 0: return any(mem(t[2][0], pl(W, p)) for p in W[0])
    return any(all(mem(x, pl(W, p)) for x, p in zip(t[2], b)) for b in W[1])
@lru_cache(None)
def quo(t, W):
    if t == C: return None
    if t[0] == 0:
        x = t[2][0]; i = next(i for i, p in enumerate(W[0]) if mem(x, pl(W, p)))
        q = quo(x, pl(W, W[0][i]))
        return (W[0][:i] + (() if q is None else (q,)) + W[0][i+1:], W[1])
    i, b = next((i, b) for i, b in enumerate(W[1]) if all(mem(x, pl(W, p)) for x, p in zip(t[2], b)))
    new = []
    for j in range(3):
        q = quo(t[2][j], pl(W, b[j]))
        if q is not None: new.append(b[:j] + (q,) + b[j+1:])
    return (W[0], W[1][:i] + tuple(new) + W[1][i+1:])
G = lambda s: (0, 0, 0, s)
@lru_cache(None)
def val(W):
    A = [[], [], [], []]
    for b in [(p,) for p in W[0]] + list(W[1]):
        A[sum(p is None for p in b)].append(G(srt(val(p) for p in b if p is not None)))
    d = srt(A[0] + [0])
    return lift(G(d)) if A[3] else (0, G(srt(A[2])), G(srt(A[1])), d)
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); N, S, mxl = map(int, sys.argv[2:5])
    steps = nd = out = 0; longest = big = deep = 0
    for _ in range(N):
        seq, W = [], W0
        for _ in range(80):
            t = rnd(random.randint(2, S))
            if any(le(a, t) for a in seq): continue
            if not mem(t, W): out += 1; print('OUTSIDE', seq, t); break
            V = quo(t, W); steps += 1; v = val(V); assert printable(v)
            if W != W0 and cmp(v, val(W)) >= 0: nd += 1; print('NOT DECREASING', seq, t)
            seq.append(t); W = V; big = max(big, len(W[0]) + len(W[1])); deep = max(deep, dep(v))
            for _ in range(12):
                s = rnd(random.randint(1, S))
                if not any(le(a, s) for a in seq) and not mem(s, W): out += 1; print('OUTSIDE', seq, s)
            if len(seq) >= mxl or big > 3000: break
        longest = max(longest, len(seq))
    print(f'steps {steps}, not decreasing {nd}, terms outside {out}; longest {longest}, most boxes {big}, highest stage {deep}')
