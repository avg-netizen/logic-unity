"""Coverings between Qi's basic Laver patterns, and rank monotonicity (I1 component 5).

Draft note: notes/drafts/I1-WQO-COVERINGS-draft.md.  Bounded, exact computations; a
rank marked "inferred" comes from blp_census.infer on E(0..3) (a guess at a limit).

A pattern p of length n has names 0..n+1 (Qi's theta_0 < ... < theta_{n+1}) and, for each
row i = (s, l), an embedding j_i with crit = s[0] and arrows s[k] -> s[k+l]
(Qi, def. of basic Laver system, clause 2).  Relations tested:

  prefix   P is Q.del^k.
  cover    (realization covering; the analogue of Wilken's coverings) an increasing
           f : names(P) -> names(Q) fixing 0, 1, 2 such that every row of P has a row of Q
           with crit f(crit) and containing every arrow f(x) -> f(y).  Any realization
           (theta, j) of Q then gives one of P: theta o f with the matched embeddings.
  embed    cover, and the matched Q row restricted to f[names(P)] is exactly f(row).
  fcover   on forest patterns: Carlson's covering of order-1 patterns
           (X, <=_0 = listing order, <=_1 = ancestor), i.e. an increasing injection of
           nodes preserving the ancestor relation forward.
  kruskal  on forest patterns: increasing injection of nodes with x anc y <=> f(x) anc f(y)
           (an ordered topological embedding; inf-preservation not required).

    python3 i1_wqo_coverings.py [all|rank|mono|anti|forest]
"""
from __future__ import annotations

import itertools
import json
import sys
from functools import lru_cache

import blp as B
import forest_rank as fr
import qi_patterns as qp
import r1
from blp_census import Unknown, infer
from i1_small_census import patterns

sys.setrecursionlimit(20000)


# ---- structure of a pattern -------------------------------------------------------------
def row_maps(p):
    out = []
    for s, l in zip(*p):
        out.append((s[0], {s[k]: s[k + l] for k in range(len(s) - l)}))
    return out


def _search(P, Q, exact):
    n, m = B.length(P), B.length(Q)
    if n > m:
        return None
    rp, rq = row_maps(P), row_maps(Q)
    f = {0: 0, 1: 1, 2: 2}

    def row_ok(i, exact=False):
        c, mp = rp[i - 1]
        img = set(f.values())
        inv = {v: k for k, v in f.items()}
        for cq, mq in rq:
            if cq != f[c]:
                continue
            if any(mq.get(f[x]) != f[y] for x, y in mp.items()):
                continue
            if exact:
                bad = False
                for x in f:
                    y = mq.get(f[x])
                    if y is not None and y in img and mp.get(x) != inv[y]:
                        bad = True
                        break
                if bad:
                    continue
            return True
        return False

    def go(name):
        # rows whose names are all <= name-1 have been checked; row i uses names <= i+1
        if name == n + 2:
            if exact and not all(row_ok(i, True) for i in range(1, n + 1)):
                return None
            return dict(f)
        lo = f[name - 1] + 1
        for v in range(lo, m + 2 - (n + 1 - name)):
            f[name] = v
            if name >= 2 and not row_ok(name - 1):
                continue
            r = go(name + 1)
            if r is not None:
                return r
        f.pop(name, None)
        return None

    # rows 1, 2 use names <= 3
    if not row_ok(1):
        return None
    return go(3)


def cover(P, Q):
    return _search(P, Q, False)


def embed(P, Q):
    return _search(P, Q, True)


def prefix(P, Q):
    n = B.length(P)
    return P[0] == Q[0][:n] and P[1] == Q[1][:n]


# ---- ranks ------------------------------------------------------------------------------
def forest_seq(p):
    seq = fr.decode_pointers(p)
    if seq is not None and qp.is_depth_first(seq):
        return seq
    return None


def rank(p, memo, budget, flags):
    sub = {}
    v = _rank(p, memo, budget, sub)
    if sub.get("inferred"):
        flags["inferred"] = True
    return v


def _rank(p, memo, budget, flags):
    """Qi's rank, exact on forest patterns (Theorem O, raw_theorem_O in Lean); elsewhere the
    raw recursion with limits inferred from E(0..3) (flags['inferred'] is set)."""
    if p in memo:
        v, inf = memo[p]
        if inf:
            flags["inferred"] = True
        return v
    budget[0] -= 1
    if budget[0] < 0:
        raise Unknown("budget")
    seq = forest_seq(p)
    if seq is not None:
        v = fr.o(seq)
    else:
        c = B.case(p)
        if c == "zero":
            v = r1.ZERO
        elif c == "del":
            v = rank(B.delete(p), memo, budget, flags)
        elif c == "M":
            v = rank(B.M(p), memo, budget, flags)
        elif c == "successor":
            v = r1.add(rank(B.delete(p), memo, budget, flags), r1.ONE)
        else:
            flags["inferred"] = True
            v = infer([rank(B.E(p, m), memo, budget, flags) for m in range(4)])
    memo[p] = (v, bool(flags.get("inferred")))
    return v


def ranked(kmax, budget=4000):
    memo, out = {}, {}
    unknown = 0
    for k in range(0, kmax + 1):
        it = [B.ZERO] if k == 0 else patterns(k)
        for p in it:
            flags = {}
            try:
                v = rank(p, memo, [budget], flags)
            except (Unknown, RecursionError, AssertionError):
                unknown += 1
                continue
            out[p] = (v, bool(flags) and forest_seq(p) is None)
    return out, unknown


# ---- forest-level relations --------------------------------------------------------------
def anc(seq):
    """ancestor sets (proper) of nodes 1..k of a pointer sequence"""
    A = {0: set()}
    for i, u in enumerate(seq, 1):
        A[i] = (A[u] | {u}) if u else set()
    return A


def forest_rel(x, y, mode):
    """x, y depth-first pointer sequences; mode 'fcover' or 'kruskal'."""
    k, m = len(x), len(y)
    Ax, Ay = anc(x), anc(y)
    f = {}

    def ok(i):
        for a in Ax[i]:
            if f[a] not in Ay[f[i]]:
                return False
        if mode == "kruskal":
            for a in range(1, i):
                if a not in Ax[i] and f[a] in Ay[f[i]]:
                    return False
        return True

    def go(i):
        if i > k:
            return True
        lo = f[i - 1] + 1 if i > 1 else 1
        for v in range(lo, m - (k - i) + 1):
            f[i] = v
            if ok(i) and go(i + 1):
                return True
        f.pop(i, None)
        return False

    return go(1)


# ---- experiments ------------------------------------------------------------------------
def show_r(v):
    return r1.show(v)


def exp_rank(kmax):
    R, unknown = ranked(kmax)
    inferred = sum(1 for v in R.values() if v[1])
    return R, {"ranked": len(R), "unresolved": unknown, "ranked by inference": inferred}


def exp_mono(R, kq=None):
    """For every pair P, Q of ranked patterns with cover(P, Q): rank P <= rank Q ?"""
    items = sorted(R.items(), key=lambda t: B.length(t[0]))
    stats = {"pairs tested": 0, "cover pairs": 0, "cover non-prefix pairs": 0,
             "embed pairs": 0, "violations": 0, "violations exact": 0,
             "del-monotone failures": 0}
    examples = []
    for Q, (rq, iq) in items:
        if B.length(Q) >= 3:
            d = B.delete(Q)
            if d in R and not (R[d][0] <= rq):
                stats["del-monotone failures"] += 1
                if len(examples) < 12:
                    examples.append(("del", B.show(d), show_r(R[d][0]), B.show(Q), show_r(rq),
                                     R[d][1] or iq))
        for P, (rp, ip) in items:
            if B.length(P) > B.length(Q) or P == Q:
                continue
            stats["pairs tested"] += 1
            f = cover(P, Q)
            if f is None:
                continue
            stats["cover pairs"] += 1
            if not prefix(P, Q):
                stats["cover non-prefix pairs"] += 1
            if embed(P, Q) is not None:
                stats["embed pairs"] += 1
            if not (rp <= rq):
                stats["violations"] += 1
                if not (ip or iq):
                    stats["violations exact"] += 1
                if len(examples) < 12:
                    examples.append(("cover", B.show(P), show_r(rp), B.show(Q), show_r(rq),
                                     ip or iq, f))
    return stats, examples


def forest_pat(seq):
    return qp.blp_of(seq)


def exp_forest(kmax):
    """On depth-first forests: (1) cover between forest patterns equals prefix;
    (2) o is monotone under fcover and kruskal; (3) bad-sequence search."""
    F = [s for k in range(0, kmax + 1) for s in fr.forests(k)]
    res = {"forests": len(F), "cover==prefix": True, "fcover violations": 0,
           "kruskal violations": 0, "fcover pairs": 0, "kruskal pairs": 0}
    ex = []
    O = {s: fr.o(s) for s in F}
    for x in F:
        px = forest_pat(x)
        for y in F:
            if len(x) > len(y) or x == y:
                continue
            py = forest_pat(y)
            c = cover(px, py) is not None
            if c != prefix(px, py):
                res["cover==prefix"] = False
                ex.append(("cover!=prefix", x, y))
            if forest_rel(x, y, "fcover"):
                res["fcover pairs"] += 1
                if not O[x] <= O[y]:
                    res["fcover violations"] += 1
                    ex.append(("fcover", x, y, show_r(O[x]), show_r(O[y])))
            if forest_rel(x, y, "kruskal"):
                res["kruskal pairs"] += 1
                if not O[x] <= O[y]:
                    res["kruskal violations"] += 1
                    ex.append(("kruskal", x, y, show_r(O[x]), show_r(O[y])))
    return res, ex[:10]


def antichain_seq(k):
    """A_k: k roots, then one child of the k-th root (pointer sequence 0^k, k)."""
    return (0,) * k + (k,)


def exp_anti(kmax):
    pats = [forest_pat(antichain_seq(k)) for k in range(1, kmax + 1)]
    bad = all(cover(pats[i], pats[j]) is None for i in range(len(pats))
              for j in range(len(pats)) if i != j)
    ranks = sorted({show_r(fr.o(antichain_seq(k))) for k in range(1, kmax + 1)})
    return {"A_1..A_%d pairwise cover-incomparable" % kmax: bad, "ranks": ranks,
            "valid": all(B.is_blp(p) for p in pats)}


def greedy_bad(pool, rel, start_len=None, limit=60):
    """Greedy longest bad sequence (no i<j with rel(P_i, P_j)), picking shortest next."""
    seqs = []
    for P in pool:
        if all(rel(Q, P) is None or rel(Q, P) is False for Q in seqs):
            seqs.append(P)
            if len(seqs) >= limit:
                break
    return seqs


def exp_bad(kmax):
    """Bad sequences among all valid patterns with <= kmax rows above the base under cover:
    the patterns that are minimal (cover no smaller one) form an antichain."""
    pool = [B.ZERO] + [p for k in range(1, kmax + 1) for p in patterns(k)]
    minimal_count = {}
    mins = []
    for P in pool:
        if not any(cover(Q, P) is not None for Q in mins if B.length(Q) < B.length(P)):
            mins.append(P)
    # mins is an upward-closed basis: every pattern covers some element of mins
    for P in mins:
        minimal_count[B.length(P)] = minimal_count.get(B.length(P), 0) + 1
    return {"basis size by length (patterns covering no shorter basis element)":
            minimal_count}


def exp_junk(kmax, budget=20000):
    """For each forest pattern P (<= kmax nodes) with last row (s, l) at index n, and each
    valid row J at index n: Q = P.del + J + (s + (n+2,))/l.  Then P covers into Q by the
    identity on names.  Report exact ranks (no inferred limit anywhere)."""
    from i1_small_census import rows_at
    memo = {}
    worst = []
    stats = {"P": 0, "Q": 0, "Q exact": 0, "rank Q < rank P": 0, "P with some smaller Q": 0}
    for k in range(1, kmax + 1):
        for seq in fr.forests(k):
            P = forest_pat(seq)
            n = B.length(P)
            s, l = P[0][-1], P[1][-1]
            top = (s + (n + 2,), l)
            rp = fr.o(seq)
            stats["P"] += 1
            best = None
            for J in rows_at(n):
                Q = (P[0][:-1] + (J[0], top[0]), P[1][:-1] + (J[1], top[1]))
                if not B.is_blp(Q):
                    continue
                stats["Q"] += 1
                assert cover(P, Q) is not None
                fl = {}
                try:
                    rq = rank(Q, memo, [budget], fl)
                except (Unknown, RecursionError, AssertionError):
                    continue
                if fl:
                    continue
                stats["Q exact"] += 1
                if rq < rp:
                    stats["rank Q < rank P"] += 1
                    if best is None or rq < best[0]:
                        best = (rq, Q)
            if best is not None:
                stats["P with some smaller Q"] += 1
                worst.append((show_r(rp), show_r(best[0]), B.show(P), B.show(best[1])))
    worst.sort(key=lambda t: -len(t[0]))
    return stats, worst[:15]


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    out = {}
    if what in ("all", "anti"):
        out["antichain"] = exp_anti(12)
    if what in ("all", "forest"):
        out["forest"] = exp_forest(int(sys.argv[2]) if len(sys.argv) > 2 else 6)
    if what in ("all", "mono"):
        k = int(sys.argv[2]) if len(sys.argv) > 2 and what == "mono" else 3
        R, st = exp_rank(k)
        out["rank census"] = st
        out["monotonicity"] = exp_mono(R)
    if what == "junk":
        out["junk"] = exp_junk(int(sys.argv[2]) if len(sys.argv) > 2 else 3, int(sys.argv[3]) if len(sys.argv) > 3 else 2000)
    if what in ("bad",):
        out["bad"] = exp_bad(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
    json.dump(out, sys.stdout, indent=1, default=str)
    print()
