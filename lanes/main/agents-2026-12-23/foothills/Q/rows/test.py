import sys, bisect
from rowrank import *
L, J, K = map(int, sys.argv[1:4])
def words(L):
    lev = [(0,)]; yield (0,)
    for _ in range(L - 1):
        nx = []
        for w in lev:
            for a in range(w[-1] + J + 1):
                v = w + (a,)
                p = [x for x in v[:-1] if x < a]
                if a == 0 or a - p[-1] <= J: nx.append(v); yield v
        lev = nx
W = list(words(L))
N = {w: nf(parse(w)) for w in W}
vals = sorted(set(N.values()))
rep = {}
for w in W: rep.setdefault(N[w], w)
bad1 = bad2 = fix = 0
for w in W:
    x = N[w]; prev = None; mx = ()
    if nf(x) != x: fix += 1; (fix < 6) and print("nf not stable", w, word(x), word(nf(x)))
    for n in range(K + 1):
        y = nf(parse(call(w, n)))
        if not y < x: bad1 += 1; (bad1 < 9) and print("not down", w, n, call(w, n), word(x), word(y)); break
        if y < mx: print("falls in n", w, n)
        mx = max(mx, y)
    i = bisect.bisect_left(vals, x)
    if i and vals[i - 1] > mx: bad2 += 1; (bad2 < 9) and print("left out", w, "nf", word(x), "best step", word(mx), "but below", rep[vals[i - 1]], word(vals[i - 1]))
print(f"L={L} J={J} K={K}: {len(W)} words, {len(vals)} ranks; not down {bad1}, left out {bad2}, unstable {fix}")
