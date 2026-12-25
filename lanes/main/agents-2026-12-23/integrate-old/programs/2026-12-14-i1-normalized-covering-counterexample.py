"""Targeted check of normalized covering monotonicity, including limit patterns
and Q1-based rank-dropping constructions (len <= 6).
"""
import sys
from pathlib import Path

CODE_DIR = Path("/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code")
sys.path.insert(0, str(CODE_DIR))

import blp as B
import i1_wqo_coverings as wc
from i1_small_census import patterns

def row_arrows(p):
    return [(s[0], {s[k]: s[k + l] for k in range(len(s) - l)}) for s, l in zip(*p)]

def covers(P, Q):
    n, m = B.length(P), B.length(Q)
    if n > m:
        return None
    rp, rq = row_arrows(P), row_arrows(Q)
    f = {0: 0, 1: 1, 2: 2}
    def row_ok(i):
        c, mp = rp[i - 1]
        fc = f[c]
        for cq, mq in rq:
            if cq == fc and all(mq.get(f[x]) == f[y] for x, y in mp.items()):
                return True
        return False
    def dfs(name):
        if name == n + 2:
            return dict(f)
        lo = f[name - 1] + 1
        hi = m + 2 - (n + 1 - name)
        for v in range(lo, hi):
            f[name] = v
            if name >= 2 and not row_ok(name - 1):
                continue
            res = dfs(name + 1)
            if res is not None:
                return res
        del f[name]
        return None
    return dfs(3)

def is_hered_norm(p):
    cur = p
    while B.length(cur) > 2:
        if B.kind(cur) not in ("successor", "limit"):
            return False
        cur = B.delete(cur)
    return True

# 1. Check Q1 = (0,1,2)/1, (0,1,2,3)/1, (0,3,4)/1, (0,1,2,3,4,5)/2 (rank 0)
Q1 = (((0,1,2), (0,1,2,3), (0,3,4), (0,1,2,3,4,5)), (1, 1, 1, 2))
print("Q1 valid:", B.is_blp(Q1), "kind:", B.kind(Q1))
memo = {}
f1 = {}
rQ1 = wc.rank(Q1, memo, [400], f1)
print("Q1 rank:", wc.show_r(rQ1), "flags:", f1)

# Try appending a 5th row to Q1 that is successor or limit
P_2roots = (((0,1,2), (0,1,2,3), (0,1,2,3,4), (0,1,2,4,5)), (1, 1, 2, 2))
P_chain2 = (((0,1,2), (0,1,2,3), (0,1,2,3,4), (2,3,4,5)), (1, 1, 2, 1))
for name, P in [("P_2roots (rank 2)", P_2roots), ("P_chain2 (rank w)", P_chain2)]:
    print(f"\nChecking {name}: valid={B.is_blp(P)}, kind={B.kind(P)}, hered={is_hered_norm(P)}")
    for mask in range(1, 1 << 6):
        s = tuple(i for i in range(6) if (mask >> i) & 1) + (6,)
        if len(s) < 3:
            continue
        for l in range(1, len(s) - 1):
            Q = (Q1[0] + (s,), Q1[1] + (l,))
            if B.is_blp(Q) and B.kind(Q) in ("successor", "limit"):
                cov = covers(P, Q)
                if cov is not None:
                    fl = {}
                    rk = wc.rank(Q, memo, [400], fl)
                    print(f"  HIT! Q = Q1 + {s}/{l} | kind={B.kind(Q)} | rank={wc.show_r(rk)} (flags={fl}) | f={cov}")


# 2. Check ALL 16 last-row-normalized len <= 4 vs ALL 336 last-row-normalized len 5
#    (allowing inferred ranks to spot candidates, then printing any violation!)
print("\n--- Full scan: all 16 norm len<=4 vs all 336 norm len 5 (incl. inferred limits) ---")
pats_le4 = list(patterns(0)) + list(patterns(1)) + list(patterns(2))
norm_le4 = [p for p in pats_le4 if B.kind(p) in ("zero", "base", "successor", "limit") or B.length(p) == 2]

norm_5 = []
seen = set()
for p in pats_le4:
    if B.length(p) != 4:
        continue
    rows, steps = p
    for mask in range(1, 1 << 6):
        s = tuple(i for i in range(6) if (mask >> i) & 1) + (6,)
        if len(s) < 3:
            continue
        for l in range(1, len(s) - 1):
            cand = (rows + (s,), steps + (l,))
            if cand not in seen and B.is_blp(cand) and B.kind(cand) in ("successor", "limit"):
                seen.add(cand)
                norm_5.append(cand)

def get_rank(p, budget=400):
    fl = {}
    try:
        rk = wc.rank(p, memo, [budget], fl)
        return rk, bool(fl.get("inferred"))
    except Exception:
        return None, False

r4 = {p: get_rank(p, 400) for p in norm_le4}
r5 = {p: get_rank(p, 400) for p in norm_5}
print(f"norm_le4: {len(norm_le4)}, ranked (incl inferred): {sum(v[0] is not None for v in r4.values())}")
for p in norm_le4:
    rk, inf = r4[p]
    print(f"  norm4: {B.show(p)} | kind={B.kind(p)} | hered={is_hered_norm(p)} | rank={wc.show_r(rk) if rk is not None else '?'} (inf={inf})")

print(f"norm_5: {len(norm_5)}, ranked (incl inferred): {sum(v[0] is not None for v in r5.values())}")
pairs = 0
nonpref = 0
viols = []
for P in norm_le4:
    rP, infP = r4[P]
    if rP is None:
        continue
    for Q in norm_5:
        rQ, infQ = r5[Q]
        if rQ is None:
            continue
        f = covers(P, Q)
        if f is not None:
            pairs += 1
            if not wc.prefix(P, Q):
                nonpref += 1
            if rP > rQ:
                viols.append((P, Q, f, rP, infP, rQ, infQ))

print(f"Total cover pairs (norm_le4 -> norm_5): {pairs} (non-prefix: {nonpref}), violations: {len(viols)}")
for P, Q, f, rP, infP, rQ, infQ in viols[:10]:
    print("  VIOLATION!")
    print(f"    P: {B.show(P)} | kind={B.kind(P)} | hered={is_hered_norm(P)} | rank={wc.show_r(rP)} (inf={infP})")
    print(f"    Q: {B.show(Q)} | kind={B.kind(Q)} | hered={is_hered_norm(Q)} | rank={wc.show_r(rQ)} (inf={infQ})")
    print(f"    f: {f}")
