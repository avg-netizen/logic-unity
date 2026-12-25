"""long.py: a *long* row has 2l+1 entries (last one hidden): call M copies everything from the pivot up to the band bottom V[0].  A row with 2l entries (*short* here) copies only up to the next point of U.
Carrying as in carry.py, once with any port rows, once with long port rows only (this is what the simulation of zfc-lower needs)."""
from design2 import *
import carry
G, v = tape([((2, 3, 4), 1), ((3, 4, 5), 1), ((4, 5, 6), 1), ((5, 6, 7), 1), ((6, 7, 8), 1), ((0, 1, 2, 3, 8, 9), 3), ((3, 4, 5, 6, 8, 9, 10), 3), ((6, 7, 10, 11), 1), ((0, 1, 2, 10, 11, 12), 3)])
orig = carry.smap
def longmap(X, r): return orig(X, r) if len(X[0][r - 1]) == 2 * X[1][r - 1] + 1 else {}
def best(X, f, lo, only):
    carry.smap = longmap if only else orig; K = lo
    while carries(X, f(K + 1), None, 4000): K += 1
    carry.smap = orig; return K
if __name__ == '__main__':
    assert v
    for name, T in (('G', G), ('F', F), ('D', mk(((2, 3, 4, 5), 1), ((2, 3, 4, 5, 6), 2), ((4, 5, 6, 7), 1))), ('p_BO', Q.P_BO)):
        for m in (1, 2, 3):
            Y = Q.E(T, m) if Q.case(T) == 'limit' else T; r = {(n, o): 0 for n in ('seed', 'three', 'four') for o in (0, 1)}; t0 = time.time(); i = 0; lr = 0
            while Y and len(Y[0]) < 220 and time.time() - t0 < 9 and Q.case(Y) != 'zero':
                for n, f in (('seed', seed), ('three', three), ('four', four)):
                    for o in (0, 1): r[n, o] = best(Y, f, r[n, o], o)
                Y = call(Y, 1); i += 1
            print(name, 'm', m, 'calls', i, 'any rows:', [r[n, 0] for n in ('seed', 'three', 'four')], ' long rows only:', [r[n, 1] for n in ('seed', 'three', 'four')], flush=True)
            if Q.case(T) != 'limit': break
