"""tight.py: long rows (2l+1 entries, l >= 3) that are longer than every row of the tape we started from ("grown").  Such a row was completed at some time; then Pa(V0) = last point of U ("tight").
Counted along random calls: grown long rows, how many are not tight, and the largest number of grown long rows of different length with one band bottom V0."""
import random
from long import *
def grown(X, w0):
    d = {}; n = bad = 0
    for s, l in zip(*X):
        if len(s) == 2 * l + 1 and len(s) > w0:
            n += 1; bad += X[0][s[l] - 1][-3] != s[l - 1]; d.setdefault(s[l], set()).add(l)
    return n, bad, max(map(len, d.values()), default=0)
def rand(rng):
    t = list(zip(*mk())); k = rng.randint(5, 9)
    while len(t) < k:
        for _ in range(40):
            i = len(t) + 1; p = tuple(sorted(rng.sample(range(i), rng.randint(1, min(i, 5))))); s = p + (i, i + 1)
            l = 1 if len(s) == 3 else (len(s) - 1) // 2 if len(s) % 2 else rng.choice((len(s) // 2, len(s) // 2 - 1))
            if ok(t + [(s, l)]): t.append((s, l)); break
        else: return None
    return tuple(x for x, _ in t), tuple(l for _, l in t)
if __name__ == '__main__':
    rng = random.Random(5); t0 = time.time()
    for name, T in (('G', G), ('F', F), ('D', mk(((2, 3, 4, 5), 1), ((2, 3, 4, 5, 6), 2), ((4, 5, 6, 7), 1))), ('p_BO', Q.P_BO), ('random', None)):
        N = B = M = tapes = 0; t1 = time.time(); ex = None
        while time.time() - t1 < (12 if T else 45):
            X = X0 = T or rand(rng)
            if X is None: continue
            w0 = max(map(len, X[0])); tapes += 1
            for _ in range(60):
                X = call(X, rng.choice((1, 1, 2, 3)))
                if X is None or Q.case(X) == 'zero' or len(X[0]) > 160: break
                n, b, k = grown(X, w0); N += n; B += b
                if k > M: M = k; ex = Q.show(X0)
        print(name, 'starts', tapes, 'grown long rows', N, 'not tight', B, 'most with one V0', M, ex if M > 1 else '', flush=True)
