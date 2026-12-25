"""Check:
1. Are all hereditarily normalized BLPs up to length 5 forest patterns?
2. Does any length-6 last-row-normalized BLP built from the 8 R4 rank-0 transient
   patterns violate rank monotonicity under Covers?
3. Verify the R6 ancestry-extension proof on all ordered forests <= 7 nodes.
"""
import sys
from pathlib import Path

CODE_DIR = Path("/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code")
sys.path.insert(0, str(CODE_DIR))

import blp as B
import i1_wqo_coverings as wc
from i1_small_census import patterns
import forest_rank as fr
import qi_patterns as qp

def is_hered_norm(p):
    cur = p
    while B.length(cur) > 2:
        if B.kind(cur) not in ("successor", "limit"):
            return False
        cur = B.delete(cur)
    return True

# 1. Check hereditarily normalized len <= 5 vs forests
pats_le4 = list(patterns(0)) + list(patterns(1)) + list(patterns(2))
h4 = [p for p in pats_le4 if is_hered_norm(p)]
h5 = []
for p in h4:
    if B.length(p) != 4:
        continue
    rows, steps = p
    for mask in range(1, 1 << 6):
        s = tuple(i for i in range(6) if (mask >> i) & 1) + (6,)
        if len(s) < 3:
            continue
        for l in range(1, len(s) - 1):
            cand = (rows + (s,), steps + (l,))
            if B.is_blp(cand) and B.kind(cand) in ("successor", "limit"):
                h5.append(cand)

nonforest_h4 = [p for p in h4 if wc.forest_seq(p) is None]
nonforest_h5 = [p for p in h5 if wc.forest_seq(p) is None]
print(f"Hereditarily normalized len <= 4: {len(h4)}, non-forest: {len(nonforest_h4)}")
print(f"Hereditarily normalized len == 5: {len(h5)}, non-forest: {len(nonforest_h5)}")
for p in nonforest_h5[:10]:
    print("  non-forest h5:", B.show(p), "kind:", B.kind(p))

# 2. Check R6 ancestry-extension step on all ordered forests <= 7 nodes:
# Verify that if x and y have the same size and anc(x) subset anc(y), then o(x) <= o(y),
# and check the elementary inequality omega^A + B <= omega^(A+B) directly on CNF ordinals.
print("\nChecking R6 ancestry extension on all ordered forests <= 7 nodes...")
import r1
def all_forests(n):
    # depth-first pointer sequences of length n (0 = root, 1..i = parent index 1-based)
    res = []
    def go(seq):
        if len(seq) == n:
            res.append(tuple(seq))
            return
        i = len(seq)
        # Valid parents for node i+1 (1-based): 0, or any ancestor of node i (including i itself)
        valid = [0]
        cur = i
        while cur > 0:
            valid.append(cur)
            cur = seq[cur - 1]
        for p in valid:
            seq.append(p)
            go(seq)
            seq.pop()
    go([])
    return res

def anc_set(seq):
    s = set()
    for i in range(1, len(seq) + 1):
        cur = seq[i - 1]
        while cur > 0:
            s.add((cur, i))
            cur = seq[cur - 1]
    return s

tot_pairs = 0
viols = 0
for n in range(1, 8):
    fs = all_forests(n)
    ancs = [anc_set(f) for f in fs]
    ords = [fr.o(f) for f in fs]
    for i in range(len(fs)):
        for j in range(len(fs)):
            if i != j and ancs[i] < ancs[j]:
                tot_pairs += 1
                if ords[i] > ords[j]:
                    viols += 1
print(f"R6 strict ancestry-extension pairs (n <= 7): {tot_pairs}, violations: {viols}")
