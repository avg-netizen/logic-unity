"""design.py: a tape made for the purpose.  Chain 3 < 4 < ... < y (each the P-parent of the next), then a band p, q, s:
 p (P-parent y), q = (0,1,2,3,q,q+1)/3, s = (3,4,5,p,q,s,s+1)/3, then g = (x,y,g,g+1)/1 and the limit row (0,1,2,g,g+1,g+2)/3.
E makes 2^m + ... copies of g; each call M at a g puts [y..g) once more above y, so the chain from p down to 5 grows, and the completion of s gets longer."""
import itertools
from carry import *
def opts(r, c):           # rows r with P(r) = c
    o = [((c, r, r + 1), 1), ((0, c, r, r + 1), 1), ((c - 1, c, r, r + 1), 1), ((0, 1, 2, c, r, r + 1), 3), ((0, 1, c, r, r + 1), 2)]
    return [(tuple(s), l) for s, l in o if len(set(s)) == len(s) and list(s) == sorted(s)]
def ok(t):
    try: return Q.is_blp((tuple(x for x, _ in t), tuple(l for _, l in t)))
    except Exception: return False
def build(y):
    base = [((0, 1, 2), 1), ((0, 1, 2, 3), 1)]; p, q, s, g = y + 1, y + 2, y + 3, y + 4
    levels = [opts(r, r - 1) + ([((0, r, r + 1), 1), ((0, 1, 2, 3, 4), 2)] if r == 3 else []) for r in range(3, y + 1)]
    levels += [opts(p, y) + [((0, p, p + 1), 1)], [((0, 1, 2, 3, q, q + 1), 3)], [((3, 4, 5, p, q, s, s + 1), 3)], [((y - 1, y, g, g + 1), 1)], [((0, 1, 2, g, g + 1, g + 2), 3)]]
    out = []; far = [0]
    def rec(t, i):
        if i == len(levels): out.append(t); return
        for r in levels[i]:
            if ok(t + [r]): far[0] = max(far[0], i + 1); rec(t + [r], i + 1)
    rec(base, 0); return out, far[0], len(levels)
if __name__ == '__main__':
    for y in (6, 7):
        out, far, n = build(y); print('y', y, 'valid', len(out), 'reached level', far, 'of', n, flush=True)
        for t in out[:4]:
            X = tuple(x for x, _ in t), tuple(l for _, l in t); print(Q.show(X), Q.case(X)); res = []
            for m in (1, 2, 3):
                Y = Q.E(X, m); K = 0
                for i in range(2 ** m + 2):
                    while carries(Y, seed(K + 1), None, 3000): K += 1
                    if Q.case(Y) != 'M' or len(Y[0]) > 400: break
                    Y = Q.M(Y)
                res.append((K, len(Y[0]), max(map(len, Y[0]))))
            print('   m = 1, 2, 3: (largest K, rows, longest row)', res, flush=True)
