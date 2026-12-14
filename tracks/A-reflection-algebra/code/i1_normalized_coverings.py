"""Rank monotonicity of the realization covering on normalized patterns (I1 component 5).

Draft note: notes/drafts/I1-NORMALIZED-COVERINGS-draft.md.  Extends the length <= 5 probe
of the Gemini round (_Inbox/gemini/logic-unity/processed/2026-12-14-i1-normalized-*.py)
to length 6.

Classes (length = number of rows, base = 2):
  LRN  last-row normalized: the last row is a root (0,1,2,n,n+1)/2 or a limit row
       (0,1,2,a,n,n+1)/3 (Qi's successor / limit kinds), or the pattern is the base.
  HN   hereditarily normalized: every row above the base is such a node row, i.e. the
       pattern is a pointer list u_1..u_k with u_i in {0} u [1, i) (row i+2 has
       a = u_i + 2).  Forest patterns are the depth-first pointer lists.

Ranks (Qi's Def. 4.10, the relation HasRankRaw of RawBLP.lean), with a tag:
  exact    forest patterns (Theorem O), the zero/del/succ/M clauses, and limits by the
           closed-block rule below;
  inferred a limit read off E(1..4) (flagged; never reported as exact).
Closed-block rule (paper proof in the draft, section 2): on an HN pattern whose last row
points to a and whose rows a..n point only to 0 or into a..n, rank = r(rows < a) +
w^(e+1), e the leading exponent of r(rows a..n relocated to start at 3).

    python3 i1_normalized_coverings.py target          # task 1: the five-row pattern
    python3 i1_normalized_coverings.py hn K            # HN census and prefix monotonicity
    python3 i1_normalized_coverings.py lrn N [BUDGET]  # LRN covers from length <= N-1 and
                                                       # same length into length N
    python3 i1_normalized_coverings.py mf N [BUDGET]   # the same for M-free patterns (no
                                                       # prefix in the transient M case)
    python3 i1_normalized_coverings.py mfsample N S [BUDGET]  # S random M-free length-N Q
                                                       # (seed 1) against all P of length <= N-2
    python3 i1_normalized_coverings.py live N [S]      # live covering (targets: node rows)
"""
from __future__ import annotations

import itertools
import json
import sys
import time

import blp as B
import forest_rank as fr
import i1_wqo_coverings as wc
import r1
from i1_small_census import patterns, rows_at
from r1 import ONE, ZERO, add, power

sys.setrecursionlimit(50000)


class Unknown(Exception):
    pass


# ---- classes --------------------------------------------------------------------------
def node_row(u, i):
    """row i for pointer u (u = 0: root; else parent node u, i.e. row u + 2)."""
    return ((0, 1, 2, i, i + 1), 2) if u == 0 else ((0, 1, 2, u + 2, i, i + 1), 3)


def hn_pat(ptrs):
    rows, steps = [(0, 1, 2), (0, 1, 2, 3)], [1, 1]
    for k, u in enumerate(ptrs):
        s, l = node_row(u, k + 3)
        rows.append(s)
        steps.append(l)
    return tuple(rows), tuple(steps)


def hn_lists(k):
    return itertools.product(*[range(j + 1) for j in range(k)])


def is_lrn(p):
    return B.length(p) == 2 or B.kind(p) in ("successor", "limit")


def is_hn(p):
    return fr.decode_pointers(p) is not None


# ---- ordinals -------------------------------------------------------------------------
def lead_exp(a):
    return a[0][0]


def infer(seq):
    """Guess sup of a strictly increasing sequence of CNFs (inference, flagged)."""
    a, b = seq[-2], seq[-1]
    if not (a < b):
        raise Unknown("not increasing")
    i = 0
    while i < len(a) and i < len(b) and a[i] == b[i]:
        i += 1
    beta = b[:i]
    for s in seq[1:]:
        if s[:i] != beta or len(s) <= i:
            raise Unknown("no common prefix")
    exps = [s[i][0] for s in seq[1:]]
    coefs = [s[i][1] for s in seq[1:]]
    if len(set(exps)) == 1:
        if not all(x < y for x, y in zip(coefs, coefs[1:])):
            raise Unknown("coefficients")
        return add(beta, power(add(exps[0], ONE)))
    if all(x < y for x, y in zip(exps, exps[1:])):
        return add(beta, power(infer([()] + exps)))
    raise Unknown("unrecognized")


# ---- HN ranks -------------------------------------------------------------------------
def hn_rank(ptrs, memo, depth=0):
    """(rank, exact) for an HN pointer list; Unknown if out of reach."""
    if ptrs in memo:
        return memo[ptrs]
    if depth > 200 or len(ptrs) > 300:
        raise Unknown("depth")
    if not ptrs:
        v = (ZERO, True)
    elif fr.decode_pointers(hn_pat(ptrs)) is not None and wc.forest_seq(hn_pat(ptrs)) is not None:
        v = (fr.o(ptrs), True)
    elif ptrs[-1] == 0:
        r, e = hn_rank(ptrs[:-1], memo, depth + 1)
        v = (add(r, ONE), e)
    else:
        t = ptrs[-1]                       # block = nodes t .. k-1 (1-based)
        head, block = ptrs[:t - 1], ptrs[t - 1:-1]
        if all(u == 0 or u >= t for u in block):
            rel = tuple(u - (t - 1) if u else 0 for u in block)
            rh, eh = hn_rank(head, memo, depth + 1)
            rb, eb = hn_rank(rel, memo, depth + 1)
            v = (add(rh, power(add(lead_exp(rb), ONE))), eh and eb)
        else:
            seq = []
            ex = True
            for m in range(1, 4):
                q = fr.repeat_subtree(ptrs, m)
                r, e = hn_rank(q, memo, depth + 1)
                seq.append(r)
                ex = ex and e
            v = (infer(seq), False)
    memo[ptrs] = v
    return v


def check_block_rule(kmax):
    """The E-terms of an HN limit pattern are the pointer lists repeat_subtree(ptrs, m)."""
    bad = 0
    tot = 0
    for k in range(1, kmax + 1):
        for ptrs in hn_lists(k):
            p = hn_pat(ptrs)
            if ptrs[-1] == 0:
                continue
            for m in range(0, 4):
                tot += 1
                if B.E(p, m) != hn_pat(fr.repeat_subtree(ptrs, m)):
                    bad += 1
    return {"E-term checks": tot, "mismatches": bad}


# ---- general ranks --------------------------------------------------------------------
def rank(p, memo, budget):
    """(rank, exact) by Qi's recursion; HN patterns via hn_rank."""
    chain = []
    while True:
        if p in memo:
            v = memo[p]
            break
        d = fr.decode_pointers(p)
        if d is not None:
            v = hn_rank(d, memo.setdefault("hn", {}))
            break
        budget[0] -= 1
        if budget[0] < 0:
            raise Unknown("budget")
        chain.append(p)
        c = B.case(p)
        if c == "zero":
            v = (ZERO, True)
            break
        if c == "del":
            p = B.delete(p)
        elif c == "M":
            p = B.M(p)
            if B.length(p) > 400:
                raise Unknown("long")
        elif c == "successor":
            r, e = rank(B.delete(p), memo, budget)
            v = (add(r, ONE), e)
            break
        else:
            seq, ex = [], True
            for m in range(1, 5):
                r, e = rank(B.E(p, m), memo, budget)
                seq.append(r)
                ex = ex and e
            v = (infer(seq), False)
            break
    for q in chain:
        memo[q] = v
    return v


def try_rank(p, memo, budget):
    try:
        return rank(p, memo, [budget])
    except (Unknown, RecursionError, AssertionError):
        return None


# ---- coverings ------------------------------------------------------------------------
def arrows(s, l):
    return frozenset((s[k], s[k + l]) for k in range(len(s) - l))


ROWS = {}


def row_id(r):
    if r not in ROWS:
        ROWS[r] = len(ROWS)
    return ROWS[r]


def same_length_mask(Q, universe):
    """bitmask of rows r (crit, arrows) that land in some row of Q under the identity"""
    qa = [(s[0], arrows(s, l)) for s, l in zip(*Q)]
    m = 0
    for (s, l), i in universe.items():
        c, a = s[0], arrows(s, l)
        if any(c == cq and a <= aq for cq, aq in qa):
            m |= 1 << i
    return m


def pat_mask(P, universe):
    m = 0
    for r in zip(*P):
        m |= 1 << universe[r]
    return m


# ---- experiments ----------------------------------------------------------------------
def exp_target():
    X = B.blp((0, 1, 2), 1, (0, 1, 2, 3), 1, (0, 1, 2, 3, 4), 2, (0, 1, 2, 4, 5), 2,
              (0, 1, 2, 3, 5, 6), 3)
    memo = {}
    terms = []
    for m in range(0, 6):
        e = B.E(X, m)
        terms.append({"m": m, "length": B.length(e), "forest": wc.forest_seq(e) is not None,
                      "roots only": set(e[1][2:]) == {2}, "rank": r1.show(fr.o(wc.forest_seq(e)))})
    r, ex = rank(X, memo, [10 ** 5])
    return {"pattern": B.show(X), "valid": B.is_blp(X), "case": B.case(X),
            "pointers": fr.decode_pointers(X), "E terms": terms,
            "rank": r1.show(r), "exact": ex}


def exp_hn(kmax):
    memo = {}
    out = {"block rule E-check": check_block_rule(min(kmax, 6))}
    R = {}
    for k in range(0, kmax + 1):
        st = {"patterns": 0, "forest": 0, "exact": 0, "inferred": 0, "unknown": 0}
        for ptrs in hn_lists(k):
            st["patterns"] += 1
            if wc.forest_seq(hn_pat(ptrs)) is not None:
                st["forest"] += 1
            try:
                r, e = hn_rank(ptrs, memo)
            except (Unknown, RecursionError):
                st["unknown"] += 1
                continue
            R[ptrs] = (r, e)
            st["exact" if e else "inferred"] += 1
        out["k=%d" % k] = st
    # Covers = prefix on HN (checked), so monotonicity = rank(prefix) <= rank
    viol, viol_exact, pairs = [], 0, 0
    for ptrs, (r, e) in R.items():
        for j in range(len(ptrs)):
            pre = ptrs[:j]
            if pre in R:
                pairs += 1
                if not (R[pre][0] <= r):
                    viol.append((pre, ptrs, r1.show(R[pre][0]), r1.show(r)))
                    if e and R[pre][1]:
                        viol_exact += 1
    out["prefix pairs"] = pairs
    out["violations"] = len(viol)
    out["violations exact"] = viol_exact
    out["examples"] = viol[:10]
    # covers between HN patterns of length <= 2 + min(kmax,4) is exactly prefix
    kk = min(kmax, 4)
    allp = [hn_pat(t) for k in range(kk + 1) for t in hn_lists(k)]
    ok, cp = True, 0
    for P in allp:
        for Q in allp:
            if B.length(P) <= B.length(Q):
                c = wc.cover(P, Q) is not None
                cp += c
                if c != wc.prefix(P, Q):
                    ok = False
    out["HN covers == prefix (len <= %d)" % (kk + 2)] = ok
    out["HN cover pairs"] = cp
    nonforest = [t for t in R if wc.forest_seq(hn_pat(t)) is None]
    out["sample non-forest ranks"] = [(t, r1.show(R[t][0]), R[t][1]) for t in nonforest[:30]]
    return out


def exp_lrn(N, budget, tlimit=800):
    t0 = time.time()
    memo = {}
    pools = {2: [B.ZERO]}
    for n in range(3, N + 1):
        pools[n] = [p for p in patterns(n - 2) if is_lrn(p)]
    R = {}
    st = {}
    for n in range(2, N + 1):
        c = {"patterns": len(pools[n]), "exact": 0, "inferred": 0, "unknown": 0, "HN": 0}
        for p in pools[n]:
            if is_hn(p):
                c["HN"] += 1
            v = try_rank(p, memo, budget)
            if v is None:
                c["unknown"] += 1
                continue
            R[p] = v
            c["exact" if v[1] else "inferred"] += 1
        st["length %d" % n] = c
    st["rank time s"] = round(time.time() - t0, 1)
    viol = []
    stats = {"pairs tested": 0, "cover pairs": 0, "non-prefix": 0, "violations": 0,
             "violations exact": 0, "violations with HN Q": 0}
    # shorter P into length-N Q (search), only ranked
    QN = [q for q in pools[N] if q in R]
    for n in range(2, N):
        for P in pools[n]:
            if P not in R:
                continue
            for Q in QN:
                stats["pairs tested"] += 1
                f = wc.cover(P, Q)
                if f is None:
                    continue
                stats["cover pairs"] += 1
                if not wc.prefix(P, Q):
                    stats["non-prefix"] += 1
                if not (R[P][0] <= R[Q][0]):
                    stats["violations"] += 1
                    ex = R[P][1] and R[Q][1]
                    stats["violations exact"] += ex
                    stats["violations with HN Q"] += is_hn(Q)
                    viol.append((B.show(P), r1.show(R[P][0]), B.show(Q), r1.show(R[Q][0]), ex, f))
            if time.time() - t0 > tlimit:
                stats["stopped early (time)"] = True
                break
    # same length: covers are identity maps
    universe = {}
    for P in QN:
        for r in zip(*P):
            if r not in universe:
                universe[r] = len(universe)
    qmask = {Q: same_length_mask(Q, universe) for Q in QN}
    pmask = {P: pat_mask(P, universe) for P in QN}
    same = {"pairs": 0, "violations": 0, "violations exact": 0}
    byrank = sorted(QN, key=lambda q: R[q][0])
    for P in QN:
        rp = R[P][0]
        for Q in QN:
            if P is Q or not (R[Q][0] < rp):
                continue
            if pmask[P] & ~qmask[Q] == 0:
                same["violations"] += 1
                ex = R[P][1] and R[Q][1]
                same["violations exact"] += ex
                viol.append((B.show(P), r1.show(rp), B.show(Q), r1.show(R[Q][0]), ex, "id"))
    for P in QN:
        for Q in QN:
            if P is not Q and pmask[P] & ~qmask[Q] == 0:
                same["pairs"] += 1
    viol.sort(key=lambda v: (not v[4], len(v[0])))
    return {"census": st, "shorter into length %d" % N: stats, "same length %d" % N: same,
            "examples": viol[:12], "seconds": round(time.time() - t0, 1)}


def is_mf(p):
    """M-free: no prefix of length >= 3 is in the M (transient, copyable) case."""
    for n in range(3, B.length(p) + 1):
        if B.case((p[0][:n], p[1][:n])) == "M":
            return False
    return True


def mf_patterns(N):
    """valid M-free patterns by length, built row by row (the class is prefix-closed)."""
    out = {2: [B.ZERO]}
    for n in range(3, N + 1):
        out[n] = []
        for p in out[n - 1]:
            for s, l in rows_at(n):
                q = (p[0] + (s,), p[1] + (l,))
                if B.case(q) != "M":
                    out[n].append(q)
    return out


def exp_mf(N, budget, tlimit=800):
    """M-free class: E-closure, ranks, and covering monotonicity (all pairs into length N,
    shorter P by search, same length by identity masks)."""
    t0 = time.time()
    pools = mf_patterns(N)
    memo = {}
    st, R = {}, {}
    eclos = {"limit patterns": 0, "E-terms checked": 0, "E-terms not M-free": 0, "example": None}
    for n in range(2, N + 1):
        c = {"patterns": len(pools[n]), "HN": 0, "del-last": 0, "exact": 0, "inferred": 0,
             "unknown": 0}
        for p in pools[n]:
            c["HN"] += is_hn(p)
            c["del-last"] += B.length(p) > 2 and B.case(p) == "del"
            if B.length(p) > 2 and B.case(p) == "limit":
                eclos["limit patterns"] += 1
                for m in range(1, 3):
                    e = B.E(p, m)
                    eclos["E-terms checked"] += 1
                    if not is_mf(e):
                        eclos["E-terms not M-free"] += 1
                        if eclos["example"] is None:
                            eclos["example"] = (B.show(p), m, B.show(e))
            v = try_rank(p, memo, budget)
            if v is None:
                c["unknown"] += 1
                continue
            R[p] = v
            c["exact" if v[1] else "inferred"] += 1
        st["length %d" % n] = c
    viol = []
    stats = {"pairs tested": 0, "cover pairs": 0, "non-prefix": 0, "violations": 0,
             "violations exact": 0}
    QN = [q for q in pools[N] if q in R]
    for n in range(2, N):
        for P in pools[n]:
            if P not in R:
                continue
            for Q in QN:
                stats["pairs tested"] += 1
                f = wc.cover(P, Q)
                if f is None:
                    continue
                stats["cover pairs"] += 1
                if not wc.prefix(P, Q):
                    stats["non-prefix"] += 1
                if not (R[P][0] <= R[Q][0]):
                    stats["violations"] += 1
                    ex = R[P][1] and R[Q][1]
                    stats["violations exact"] += ex
                    viol.append((B.show(P), r1.show(R[P][0]), B.show(Q), r1.show(R[Q][0]), ex, f))
        if time.time() - t0 > tlimit:
            stats["stopped early (time)"] = n
            break
    universe = {}
    for P in QN:
        for r in zip(*P):
            if r not in universe:
                universe[r] = len(universe)
    qmask = {Q: same_length_mask(Q, universe) for Q in QN}
    pmask = {P: pat_mask(P, universe) for P in QN}
    same = {"pairs": 0, "violations": 0, "violations exact": 0}
    for P in QN:
        for Q in QN:
            if P is not Q and pmask[P] & ~qmask[Q] == 0:
                same["pairs"] += 1
                if not (R[P][0] <= R[Q][0]):
                    same["violations"] += 1
                    ex = R[P][1] and R[Q][1]
                    same["violations exact"] += ex
                    viol.append((B.show(P), r1.show(R[P][0]), B.show(Q), r1.show(R[Q][0]), ex, "id"))
    viol.sort(key=lambda v: (not v[4], len(v[0])))
    return {"census": st, "E-closure": eclos, "shorter into length %d" % N: stats,
            "same length %d" % N: same, "examples": viol[:12],
            "seconds": round(time.time() - t0, 1)}


def exp_mf_sample(N, nsample, budget, seed=1, tlimit=800):
    """M-free patterns of length N: a random sample of Q (seeded), all ranked M-free P of
    length <= N-2 by search (prefix pairs excluded from nothing), same-length identity
    covers inside the sample."""
    import random
    t0 = time.time()
    pools = mf_patterns(N - 1)
    rng = random.Random(seed)
    sample = []
    tries = 0
    while len(sample) < nsample and tries < 50 * nsample:
        tries += 1
        p = rng.choice(pools[N - 1])
        s, l = rng.choice(rows_at(N))
        q = (p[0] + (s,), p[1] + (l,))
        if B.case(q) != "M":
            sample.append(q)
    memo = {}
    R = {}
    for n in range(2, N - 1):
        for p in pools[n]:
            v = try_rank(p, memo, budget)
            if v is not None:
                R[p] = v
    QN = []
    for q in sample:
        v = try_rank(q, memo, budget)
        if v is not None:
            R[q] = v
            QN.append(q)
    stats = {"sample": len(sample), "sample ranked": len(QN),
             "sample exact": sum(R[q][1] for q in QN), "P ranked (len <= %d)" % (N - 2):
             sum(1 for p in R if B.length(p) <= N - 2), "pairs tested": 0, "cover pairs": 0,
             "non-prefix": 0, "violations": 0, "violations exact": 0}
    viol = []
    for P in [p for p in R if B.length(p) <= N - 2]:
        for Q in QN:
            stats["pairs tested"] += 1
            f = wc.cover(P, Q)
            if f is None:
                continue
            stats["cover pairs"] += 1
            stats["non-prefix"] += not wc.prefix(P, Q)
            if not (R[P][0] <= R[Q][0]):
                stats["violations"] += 1
                stats["violations exact"] += R[P][1] and R[Q][1]
                viol.append((B.show(P), r1.show(R[P][0]), B.show(Q), r1.show(R[Q][0]), f))
        if time.time() - t0 > tlimit:
            stats["stopped early (time)"] = True
            break
    stats["seconds"] = round(time.time() - t0, 1)
    return {"stats": stats, "examples": viol[:10]}


def live_rows(Q):
    """Q with every row that is not a base or node row (root / limit row) disabled."""
    rows, steps = [], []
    for i, (s, l) in enumerate(zip(*Q), 1):
        ok = i <= 2 or (s[:3] == (0, 1, 2) and (len(s) == 5 or (len(s) == 6 and l == 3)))
        rows.append(s if ok else (99,))
        steps.append(l if ok else 1)
    return tuple(rows), tuple(steps)


def exp_live(N, sample=None, budget=400, seed=1):
    """Live covering (P rows may land only in base / node rows of Q) on M-free patterns,
    P shorter than Q (length <= N-1 for the full census, <= N-2 for a sample)."""
    import random
    t0 = time.time()
    top = N if sample is None else N - 1
    pools = mf_patterns(top)
    memo, R = {}, {}
    for n in range(2, top + 1):
        for p in pools[n]:
            v = try_rank(p, memo, budget)
            if v is not None:
                R[p] = v
    if sample is None:
        QN = [q for q in pools[N] if q in R]
        Ps = [p for p in R if B.length(p) < N]
    else:
        rng = random.Random(seed)
        QN = []
        while len(QN) < sample:
            p = rng.choice(pools[N - 1])
            s, l = rng.choice(rows_at(N))
            q = (p[0] + (s,), p[1] + (l,))
            if B.case(q) != "M":
                v = try_rank(q, memo, budget)
                if v is not None:
                    R[q] = v
                    QN.append(q)
        Ps = [p for p in R if B.length(p) <= N - 2]
    st = {"Q": len(QN), "P": len(Ps), "pairs": 0, "live covers": 0, "non-prefix": 0,
          "violations": 0, "violations exact": 0}
    ex = []
    for Q in QN:
        Ql = live_rows(Q)
        for P in Ps:
            st["pairs"] += 1
            if wc.cover(P, Ql) is None:
                continue
            st["live covers"] += 1
            st["non-prefix"] += not wc.prefix(P, Q)
            if not (R[P][0] <= R[Q][0]):
                st["violations"] += 1
                st["violations exact"] += R[P][1] and R[Q][1]
                if len(ex) < 8:
                    ex.append((B.show(P), r1.show(R[P][0]), B.show(Q), r1.show(R[Q][0])))
    st["seconds"] = round(time.time() - t0, 1)
    return {"stats": st, "examples": ex}


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "target"
    if what == "target":
        out = exp_target()
    elif what == "hn":
        out = exp_hn(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
    elif what == "lrn":
        out = exp_lrn(int(sys.argv[2]) if len(sys.argv) > 2 else 5,
                      int(sys.argv[3]) if len(sys.argv) > 3 else 400)
    elif what == "mf":
        out = exp_mf(int(sys.argv[2]) if len(sys.argv) > 2 else 5,
                     int(sys.argv[3]) if len(sys.argv) > 3 else 400)
    elif what == "mfsample":
        out = exp_mf_sample(int(sys.argv[2]), int(sys.argv[3]),
                            int(sys.argv[4]) if len(sys.argv) > 4 else 400)
    elif what == "live":
        out = exp_live(int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else None)
    json.dump(out, sys.stdout, indent=1, default=str)
    print()
