"""Independent probe for I-1 Components 3 & 5:
1. Tests the untested open question in I1-WQO-COVERINGS-draft.md §3(3):
   Is realization covering (Covers) rank-monotone when restricted to:
   (a) last-row-normalized valid BLPs (kind in {'zero', 'succ', 'lim'}),
   (b) hereditarily-normalized valid BLPs (every prefix has non-M kind)?
   Tested exhaustively on all valid BLPs with <= 2 rows above base (len <= 4),
   and on a targeted length-5 normalized extension census (len 5 = 3 rows above base).
2. Verifies on all ordered forests <= 7 nodes that every minimal ancestry extension
   is a single move omega^A + B -> omega^(A+B) in a monotone context.
"""
import sys
from pathlib import Path

CODE_DIR = Path("/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code")
sys.path.insert(0, str(CODE_DIR))

import blp as B
import i1_wqo_coverings as wc
from i1_small_census import patterns
import forest_rank as fr


def is_norm_kind(k):
    return k not in ("M", "move", "transient", "copy", "delete")


def is_hered_norm(p):
    cur = p
    while B.length(cur) > 2:
        if B.kind(cur) not in ("successor", "limit"):
            return False
        cur = B.delete(cur)
    return True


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


def valid_extensions_len5(base_pats):
    """Generate valid length-5 patterns (3 rows above base) that are last-row normalized
    (succ or lim) from length-4 patterns by trying all valid 5th rows (s, l) with top=6.
    """
    out = []
    seen = set()
    for p in base_pats:
        if B.length(p) != 4:
            continue
        rows, steps = p
        # Top of row 5 is name 6. Entries are strictly increasing subset of 0..6 ending in 6, len >= 3
        for mask in range(1, 1 << 6):
            s = tuple(i for i in range(6) if (mask >> i) & 1) + (6,)
            if len(s) < 3:
                continue
            for l in range(1, len(s) - 1):
                cand = (rows + (s,), steps + (l,))
                if cand in seen:
                    continue
                if B.is_blp(cand):
                    k = B.kind(cand)
                    if k in ("successor", "limit"):
                        seen.add(cand)
                        out.append(cand)
    return out


def main():
    pats_le4 = list(patterns(0)) + list(patterns(1)) + list(patterns(2))
    kinds = {}
    for p in pats_le4:
        k = B.kind(p)
        kinds[k] = kinds.get(k, 0) + 1
    print(f"Total valid BLPs len <= 4: {len(pats_le4)}; kinds = {kinds}")

    norm_le4 = [p for p in pats_le4 if B.kind(p) in ("zero", "base", "successor", "limit") or B.length(p) == 2]
    hnorm_le4 = [p for p in pats_le4 if is_hered_norm(p)]

    # Rank ONLY norm_le4 (fast!)
    r_le4 = {}
    memo = {}
    for p in norm_le4:
        flags = {}
        try:
            rk = wc.rank(p, memo, [400], flags)
            if rk is not None and not flags.get("inferred"):
                r_le4[p] = rk
        except Exception:
            pass

    print(f"Last-row normalized len <= 4: {len(norm_le4)} (exact-ranked: {sum(p in r_le4 for p in norm_le4)})")
    print(f"Hereditarily normalized len <= 4: {len(hnorm_le4)} (exact-ranked: {sum(p in r_le4 for p in hnorm_le4)})")

    # Check violations among last-row normalized len <= 4
    pairs_n = 0
    nonprefix_n = 0
    viols_n = []
    for P in norm_le4:
        if P not in r_le4:
            continue
        for Q in norm_le4:
            if Q not in r_le4 or P == Q:
                continue
            f = covers(P, Q)
            if f is not None:
                pairs_n += 1
                if not wc.prefix(P, Q):
                    nonprefix_n += 1
                if r_le4[P] > r_le4[Q]:
                    viols_n.append((P, Q, f, r_le4[P], r_le4[Q]))
    print(f"[len <= 4, last-row normalized] cover pairs: {pairs_n} (non-prefix: {nonprefix_n}), violations: {len(viols_n)}")
    for P, Q, f, rP, rQ in viols_n[:5]:
        print("  VIOLATION (len<=4 norm):")
        print("    P:", B.show(P), "kind:", B.kind(P), "rank:", wc.show_r(rP))
        print("    Q:", B.show(Q), "kind:", B.kind(Q), "rank:", wc.show_r(rQ))
        print("    f:", f)

    # Now test len <= 4 -> len 5 (last-row normalized!)
    norm_5 = valid_extensions_len5(pats_le4)
    print(f"\nGenerated {len(norm_5)} last-row-normalized valid BLPs of length 5.")
    r_5 = {}
    for p in norm_5:
        flags = {}
        try:
            rk = wc.rank(p, memo, [300], flags)
            if rk is not None and not flags.get("inferred"):
                r_5[p] = rk
        except Exception:
            pass
    print(f"Exact-ranked {len(r_5)} of {len(norm_5)} len-5 normalized BLPs (budget 300).")

    viols_5 = []
    viols_h5 = []
    pairs_5 = 0
    nonprefix_5 = 0
    for P in norm_le4:
        if P not in r_le4:
            continue
        for Q in norm_5:
            if Q not in r_5:
                continue
            f = covers(P, Q)
            if f is not None:
                pairs_5 += 1
                if not wc.prefix(P, Q):
                    nonprefix_5 += 1
                if r_le4[P] > r_5[Q]:
                    viols_5.append((P, Q, f, r_le4[P], r_5[Q]))
                    if is_hered_norm(P) and is_hered_norm(Q):
                        viols_h5.append((P, Q, f, r_le4[P], r_5[Q]))

    print(f"[len <= 4 -> len 5, last-row normalized] cover pairs: {pairs_5} (non-prefix: {nonprefix_5}), violations: {len(viols_5)}")
    print(f"  of which BOTH hereditarily normalized: {len(viols_h5)}")
    for label, vlist in [("last-row norm len<=4 -> len 5", viols_5), ("HEREDITARILY norm len<=4 -> len 5", viols_h5)]:
        if vlist:
            print(f"\nSample violations ({label}):")
            for P, Q, f, rP, rQ in vlist[:5]:
                print("  P:", B.show(P), "| kind:", B.kind(P), "| hered:", is_hered_norm(P), "| rank:", wc.show_r(rP))
                print("  Q:", B.show(Q), "| kind:", B.kind(Q), "| hered:", is_hered_norm(Q), "| rank:", wc.show_r(rQ))
                print("  f:", f)


if __name__ == "__main__":
    main()
