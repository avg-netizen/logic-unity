# With + a point holds a pair: w = w^a reaches exactly lh(x) + lh(y) further iff a = w^h + w^h2 (x = w^h >= y = w^h2). Order alone.
from ordn import *
S = {Z}
for _ in range(4):
    T = sorted(S)[:60]; S |= {plus(a, (e,)) for a in T for e in T}
S = sorted(S); lh = lambda h: plus((h,), rho(h))
R = [rho(a) for a in S]
print("ordinals", len(S), "largest", show(S[-1])[:80], "| rho strictly increasing:", all(a < b for a, b in zip(R, R[1:])))
val = dict(zip(R, S)); n = bad = 0
for h in S[:120]:
    for h2 in S[:120]:
        z = plus(lh(h), lh(h2)); n += 1
        if h >= h2: bad += rho((h, h2)) != z
        # for h < h2 the value must be that of one power only or no pair at all
        elif z in val and len(val[z]) == 2: bad += 1
print("pairs", n, "bad", bad)
bad = 0                                  # tails: r of a sum is r of the parts, r(b) < w^h for b < w^h
for a in S[:300]:
    for h in S[:60]:
        if a and h > a[-1]: continue
        bad += rho(plus(a, (h,))) != plus(rho(a), lh(h)); bad += any(rho(b) >= (h,) for b in S[:200] if b < (h,))
print("rule for sums, bad", bad)
