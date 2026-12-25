"""tops.py seed seconds: as tight.py, but counts for one band bottom V0 the DIFFERENT last points of U among grown long rows (this is what ports k = 2, 3, ... of one matrix column need).
Tight rows with the same V0 have the same last point of U, so more than one needs rows that are not tight."""
from tight import *
def tops(X, w0):
    d = {}; loose = 0
    for s, l in zip(*X):
        if len(s) == 2 * l + 1 and len(s) > w0: d.setdefault(s[l], set()).add(s[l - 1]); loose += X[0][s[l] - 1][-3] != s[l - 1]
    return loose, max(map(len, d.values()), default=0)
if __name__ == '__main__':
    sd, T = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(sd); t0 = time.time(); n = 0; hist = {}; shown = 0; loosetapes = 0
    while time.time() - t0 < T:
        X0 = rand(rng)
        if X0 is None: continue
        n += 1; w0 = max(map(len, X0[0])); res = []; lo = 0
        for m in (1, 2, 3):
            X = X0; b = 0
            for _ in range(45):
                X = call(X, m)
                if X is None or Q.case(X) == 'zero' or len(X[0]) > 200: break
                a, c = tops(X, w0); lo += a; b = max(b, c)
            res.append(b)
        h = max(res); hist[h] = hist.get(h, 0) + 1; loosetapes += lo > 0
        if (h >= 2 or lo) and shown < 6: shown += 1; print(res, 'loose rows', lo, Q.show(X0), flush=True)
    print('seed', sd, 'starts', n, 'starts with loose grown rows', loosetapes, 'most different tops for one V0:', sorted(hist.items()))
