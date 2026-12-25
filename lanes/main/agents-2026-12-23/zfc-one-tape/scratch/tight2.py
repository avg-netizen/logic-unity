"""tight2.py seed seconds: random starts; the largest number of grown long rows of different length with one V0, seen along the calls with index m = 1, 2, 3, 4 at limit tapes.  Printed if >= 3."""
from tight import *
sd, T = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(sd); t0 = time.time(); n = 0; hist = {}
def far(X, w0, m):
    b = 0
    for _ in range(50):
        X = call(X, m)
        if X is None or Q.case(X) == 'zero' or len(X[0]) > 260: break
        b = max(b, grown(X, w0)[2])
    return b
while time.time() - t0 < T:
    X = rand(rng)
    if X is None: continue
    n += 1; w0 = max(map(len, X[0])); a = far(X, w0, 2); hist[a] = hist.get(a, 0) + 1
    if a >= 2:
        r = [far(X, w0, m) for m in (1, 2, 3, 4)]
        if max(r) >= 3: print(r, Q.show(X), flush=True)
print('seed', sd, 'starts', n, 'largest number at m = 2:', sorted(hist.items()))
