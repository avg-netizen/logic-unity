"""search.py seed seconds: random valid limit tapes with 6 to 9 rows; along the calls of E(m), m = 1..4, does the matrix seed ([],[0]*K) of `carry.py` appear with K growing in m?"""
import random
from carry import *
sd, T = int(sys.argv[1]), float(sys.argv[2]); rng = random.Random(sd); t0 = time.time(); n = 0; best = {}; pat = 0
def rrow(i):
    k = rng.randint(1, min(i, 6)); p = tuple(sorted(rng.sample(range(i), k)))
    if rng.random() < .3: p = (0, 1, 2) + tuple(sorted(rng.sample(range(3, i), min(len(range(3, i)), rng.randint(0, 3)))))
    s = p + (i, i + 1); return s, ((len(s) - 1) // 2 if len(s) % 2 else rng.choice((len(s) // 2, len(s) // 2 - 1))) or 1
def top(X, lo):
    K = lo
    while carries(X, seed(K + 1), None, 1500): K += 1
    return K
while time.time() - t0 < T:
    t = S0; k = rng.randint(6, 9)
    while len(t) < k:
        for _ in range(60):
            i = len(t) + 1; r = ((0, 1, 2, rng.randint(3, i - 1), i, i + 1), 3) if i == k else rrow(i); u = t + (r,)
            try: g = Q.is_blp((tuple(x for x, _ in u), tuple(l for _, l in u)))
            except Exception: g = False
            if g: t = u; break
        else: break
    if len(t) < k: continue
    X = tuple(x for x, _ in t), tuple(l for _, l in t)
    if Q.case(X) != 'limit': continue
    n += 1; res = []
    for m in (1, 2, 3):
        Y = Q.E(X, m); K = 1; w = 0
        for _ in range(14):
            if Y is None or len(Y[0]) > 130 or Q.case(Y) == 'zero': break
            K = top(Y, K); w = max(w, max(map(len, Y[0]))); Y = call(Y, 1)
        res.append((K, w))
        if m == 2 and res[1][1] <= res[0][1]: break
    pat += res[-1][0] >= 2
    if len(res) == 3 and res[2][0] > res[1][0] >= 1 and res[2][0] >= 3:
        print(res, Q.show(X), flush=True)
print('seed', sd, 'limit tapes', n, 'with K >= 2 somewhere', pat)
