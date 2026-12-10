"""A-R25.  The relocated base in general, and two patterns of rank phi(omega, 0).

Sigma[X]: a forest X of rows N (in depth-first order) whose last row is a root y, followed
by the base-critical continuation row (2, y, i, i+1)/1 -- "C(2, y)".  Sigma_k of A-R18 is
the case X = k roots.

1. relocation_facts: by Qi's operations (blp.py), three transient steps turn Sigma[X] into

       X   N(y)   C(y, y+1)   mu(X-)

   where X- is X without its last root and mu copies X- onto the unit's own triple
   (x, y', c) = (y, y+1, y+2): a root becomes the transfer row T(x, y', c), a child N(a)
   becomes the step-3 row (x, y', c, a', i, i+1) -- a limit row under a transfer row -- and
   the last copied row is put back on the base (0, 1, 2): N(c) for a root, N(a') for a child.

2. omega_facts: for X = omega + 1 (a root with a child, then a root) the end pattern is
   ... C(5,6) T(5,6,7) N(8): a limit row whose parent is the transfer row.  Its m-th term is
   ... C(5,6) T(5,6,7)^(2^m), a pattern with rows N, C, T, of rank phi(2^m, 0)
   (lean/LogicUnity/TrackA/OmegaPattern.lean).  Hence rank phi(omega, 0), in six rows.
   The same for Theta_omega = N(0) N(3) C(3,4) T(3,4,5) N(6), seven rows.

3. marker_kid_facts: what limit rows under a transfer row do (three instances).

4. beyond_facts: Sigma[X] for X = omega+2, omega^2+1, omega^omega+1 has a first term of
   rank phi(omega, 0), so rank above phi(omega, 0).

Runs in a few seconds.
"""
from __future__ import annotations

import json
import sys

import base_rows as br
import blp as B
import level3 as L3
import level3_terms as LT
import veb as v

N0 = ("N", 0)


def forests(n):
    """Forests of exactly n rows N in depth-first order."""
    level = [()]
    for i in range(3, n + 3):
        level = [s + (("N", a),) for s in level for a in [0] + list(range(3, i))
                 if L3.parse(s + (("N", a),)) is not None]
    return level


def sigma_of(X):
    assert X[-1] == N0
    p = br.to_blp(X)
    y, i = len(X) + 2, len(X) + 3
    return p[0] + ((2, y, i, i + 1),), p[1] + (1,)


def predicted_end(X):
    """X N(y) C(y, y+1) mu(X-), as a blp (len(X) >= 2)."""
    n = len(X)
    y = n + 2
    rows, steps = map(list, br.to_blp(X + (("N", y), ("C", y, y + 1))))
    x, y1, c = y, y + 1, y + 2
    for j, r in enumerate(X[:-1], 3):
        jj = j + y
        last = j == y - 1
        if r == N0:
            if last:
                rows.append((0, 1, 2, c, jj, jj + 1)); steps.append(3)
            else:
                rows.append((x, y1, c, jj, jj + 1)); steps.append(2)
        else:
            a = r[1] + y
            rows.append(((0, 1, 2) if last else (x, y1, c)) + (a, jj, jj + 1)); steps.append(3)
    return tuple(rows), tuple(steps)


def relocation_facts(max_rows=6):
    out = []
    for n in range(2, max_rows + 1):
        xs = [X for X in forests(n) if X[-1] == N0]
        ok = 0
        for X in xs:
            end, k = br.chain_end(sigma_of(X))
            ok += (k == 3 and end == predicted_end(X))
        out.append({"rows of X": n, "forests ending in a root": len(xs),
                    "three transient steps to the predicted pattern": ok})
    return out


# ---- phi(omega, 0) ---------------------------------------------------------------------------
SIGMA_OMEGA = sigma_of((N0, ("N", 3), N0))                      # six rows
THETA_OMEGA_PREFIX = (N0, ("N", 3), ("C", 3, 4), ("T", 3, 4, 5))
THETA_OMEGA = (lambda p: (p[0] + ((0, 1, 2, 6, 7, 8),), p[1] + (3,)))(br.to_blp(THETA_OMEGA_PREFIX))
SIGMA_1_OMEGA = sigma_of((N0, N0, ("N", 4), N0))                # seven rows


def seq_term(roots_term, n):
    """Lean: the terms omegaSeq / thetaSeq -- prefix roots, then a root whose child carries a
    unit with limit forest n transfer markers."""
    return ("child", roots_term, ("child", LT.NIL, ("unit", LT.NIL, LT.trs(n))))


def omega_case(p, prefix, roots_term, first, mmax=4, vmax=3):
    """p reaches a pattern of limit type whose m-th term is prefix + T^(first * 2^m ...)."""
    end, k = br.chain_end(p)
    rec = {"rows": B.length(p), "transient steps": k, "end pattern is of limit type": B.case(end) == "limit",
           "terms": []}
    T = prefix[-1]
    for m in range(mmax + 1):
        e = br.from_blp(B.E(end, m))
        cnt = first + 2 ** m - 1 if first > 1 else 2 ** m
        shape = e is not None and e == prefix[:-1] + (T,) * cnt
        item = {"m": m, "term m is prefix + T^n": shape, "n": cnt,
                "its term is the Lean term": shape and LT.term_of(e) == seq_term(roots_term, cnt)}
        if m <= vmax and shape:
            item["value"] = v.show(L3.V3(e))
            item["value is phi(n, 0)"] = v.cmp(L3.V3(e), v.phi(cnt, v.ZERO)) == 0
        rec["terms"].append(item)
    return rec


def roots_term(X):
    return LT.term_of(X)


def omega_facts():
    pre6 = (N0, ("N", 3), N0, ("N", 5), ("C", 5, 6), ("T", 5, 6, 7))
    pre7 = (N0, N0, ("N", 4), N0, ("N", 6), ("C", 6, 7), ("T", 6, 7, 8))
    return {
        "Sigma_omega = N(0) N(3) N(0) C(2,5)": omega_case(SIGMA_OMEGA, pre6, roots_term((N0, ("N", 3))), 1),
        "Theta_omega = N(0) N(3) C(3,4) T(3,4,5) N(6)": omega_case(THETA_OMEGA, THETA_OMEGA_PREFIX, LT.NIL, 1),
        "N(0) N(0) N(4) N(0) C(2,6)": omega_case(SIGMA_1_OMEGA, pre7, roots_term((N0, N0, ("N", 4))), 2),
    }


# ---- limit rows under a transfer row ---------------------------------------------------------
def raw(seq):
    """Like base_rows.to_blp, but N(a) may name any earlier row."""
    return br.to_blp(seq)


def marker_kid_facts(mmax=3):
    base = THETA_OMEGA_PREFIX
    T = ("T", 3, 4, 5)
    out = {}
    # one leaf child: the marker is repeated
    p = raw(base + (("N", 6),))
    out["T with one leaf child: term m is T^(2^m)"] = all(
        br.from_blp(B.E(p, m)) == base[:-1] + (T,) * 2 ** m for m in range(mmax + 1))
    # two leaf children: the marker with its first child is repeated
    p = raw(base + (("N", 6), ("N", 6)))
    def rep2(m):
        s, i = list(base[:-1]), 6
        for _ in range(2 ** m):
            s += [T, ("N", i)]; i += 2
        return tuple(s)
    out["T with two leaf children: term m is (T with one leaf child)^(2^m)"] = all(
        B.E(p, m) == raw(rep2(m)) for m in range(mmax + 1))
    # a child with a child: the leaf child is repeated
    p = raw(base + (("N", 6), ("N", 7)))
    out["T with a child with a child: term m is T with 2^m leaf children"] = all(
        B.E(p, m) == raw(base + (("N", 6),) * 2 ** m) for m in range(mmax + 1))
    return out


def beyond_facts():
    out = {}
    for name, X in (("omega + 2", (N0, ("N", 3), N0, N0)),
                    ("omega^2 + 1", (N0, ("N", 3), ("N", 3), N0)),
                    ("omega^omega + 1", (N0, ("N", 3), ("N", 4), N0))):
        end, _ = br.chain_end(sigma_of(X))
        e0, _ = br.chain_end(B.E(end, 0))
        s = br.from_blp(e0)
        # e0 should be  X N(y) C(y,y+1) T(y,y+1,y+2) N(T): a limit row under the transfer row
        y = len(X) + 2
        want = raw(X + (("N", y), ("C", y, y + 1), ("T", y, y + 1, y + 2), ("N", y + 3)))
        terms = [br.from_blp(B.E(e0, m)) for m in range(3)]
        shape = all(t == X + (("N", y), ("C", y, y + 1)) + (("T", y, y + 1, y + 2),) * 2 ** m
                    for m, t in enumerate(terms))
        out["X = " + name] = {
            "first term ends in a limit row under a transfer row": e0 == want,
            "its terms are ... T^(2^m), of ranks phi(2^m, 0)":
                shape and all(v.cmp(L3.V3(t), v.phi(2 ** m, v.ZERO)) == 0 for m, t in enumerate(terms)),
        }
    return out


if __name__ == "__main__":
    json.dump({"what": "the relocated base in general; patterns of rank phi(omega, 0)",
               "relocation": relocation_facts(7), "phi(omega,0)": omega_facts(),
               "limit rows under a transfer row": marker_kid_facts(),
               "above phi(omega,0)": beyond_facts()}, sys.stdout, indent=1)
