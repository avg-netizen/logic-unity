"""clean.py: which starting tapes satisfy the hypothesis RightClean of DotLongPortPayoff.grown_ports_unique, and a test of its conclusion along random calls (seed 5).
RightClean: if a row has x < v, both before its last entry, and v at a place >= step, then x <= Pa(v)."""
import sys, os, random, time
B = os.path.dirname(os.path.abspath(__file__)) + '/../../'
sys.dont_write_bytecode = True
sys.path[:0] = [B + 'zfc-one-tape/scratch']
from tops import *
def dirty(X):
    out = []
    for i, (s, l) in enumerate(zip(*X)):
        for j in range(l, len(s) - 1):
            v = s[j]
            if v > 0:
                bad = [x for x in s[:-1] if X[0][v - 1][-3] < x < v]
                if bad: out.append((i + 1, v, X[0][v - 1][-3], bad))
    return out
if __name__ == '__main__':
    D = mk(((2, 3, 4, 5), 1), ((2, 3, 4, 5, 6), 2), ((4, 5, 6, 7), 1))
    C = ((0, 1, 2), (0, 1, 2, 3), (1, 3, 4), (0, 1, 2, 4, 5), (0, 1, 2, 3, 5, 6), (5, 6, 7), (4, 7, 8)), (1, 1, 1, 2, 2, 1, 1)
    for name, T in (('counterexample of zfc-total-f, 4', C), ('G', G), ('F', F), ('D', D), ('p_BO', Q.P_BO)):
        d = dirty(T); print(name, 'rows', len(T[0]), 'valid', Q.is_blp(T), 'right-clean' if not d else 'NOT right-clean, (row, v, Pa v, x): %s' % d[:4])
    rng = random.Random(5); t0 = time.time(); n = c = calls = lost = two = longr = 0; byrows = {}
    while time.time() - t0 < 60:
        X = rand(rng)
        if X is None: continue
        n += 1; k = byrows.setdefault(len(X[0]), [0, 0]); k[0] += 1
        if dirty(X): continue
        c += 1; k[1] += 1; w0 = max(4, max(map(len, X[0])))
        for _ in range(40):
            X = call(X, rng.choice((1, 1, 2, 3)))
            if X is None or Q.case(X) == 'zero' or len(X[0]) > 160: break
            calls += 1; lost += bool(dirty(X)); two += tops(X, w0)[1] > 1; longr += tops(X, w0)[1] > 0
    print('random starts', n, 'right-clean', c, 'by number of rows (all, right-clean)', sorted(byrows.items()))
    print('calls from right-clean starts', calls, 'with a grown long row', longr, '; no longer right-clean', lost, '; two tops at one V0', two)
