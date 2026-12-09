"""A-R07.  What a short row means: canonical patterns extended by one row of step 1.

For a canonical pattern p_g (g < epsilon_0, n rows) this script records the rank (Qi's
Definition 4.10) of p_g followed by one extra row (x, n+1, n+2)/1 or (x, y, n+1, n+2)/1,
and of p_g followed by the row S = (n-1, n, n+1, n+2)/1 and a limit row pointing at S.

Proposition S (notes/A-R07.md): if p_g has at least two nodes, then M(p_g + S) is the
pattern of the pointer sequence ps(g) extended by one entry t' -- t' = k if the last node k
is a child of node k-1, and t' = t_k otherwise.  ("Do to the last node what was done to
the one before it.")  Checked here on every ordinal up to a size bound.
"""
from __future__ import annotations

import itertools
import json
import sys

import blp as B
import blp_rank as br
import qi_patterns as qp
import r1
from blp_census import Unknown


def S_continue(seq):
    k, t = len(seq), seq[-1]
    return seq + ((k if t == k - 1 else t),)


def with_rows(p, *rows_steps):
    rows = p[0] + tuple(tuple(r) for r in rows_steps[0::2])
    steps = p[1] + tuple(rows_steps[1::2])
    return rows, steps


def proposition_S(max_size):
    checked = mismatch = canonical = 0
    for g in r1.universe(max_size):
        seq = qp.ps(g)
        if len(seq) < 2:
            continue
        p = qp.blp_of(seq)
        n = len(p[0])
        q = with_rows(p, (n - 1, n, n + 1, n + 2), 1)
        want = qp.blp_of(S_continue(seq))
        checked += 1
        mismatch += (B.case(q) != "M") or (B.M(q) != want)
        canonical += br.decode_canonical(want) is not None
    return {"ordinals": checked, "mismatches": mismatch, "result_in_canonical_order": canonical}


def rank_str(p, memo, budget, cap=60):
    orig = B.M

    def capped(q):
        out = orig(q)
        if B.length(out) > cap:
            raise Unknown("pattern too long")
        return out

    B.M = capped
    flags = []
    try:
        v = br.rank(p, [budget], memo, flags)
        return r1.show(v) + (" [limit inferred]" if flags else "")
    except Unknown as e:
        return "unresolved (%s)" % e
    finally:
        B.M = orig


BASES = [("1", r1.nat(1)), ("2", r1.nat(2)), ("w", r1.OMEGA), ("w+1", r1.add(r1.OMEGA, r1.ONE)),
         ("w^2", r1.power(r1.nat(2))), ("w^w", r1.power(r1.OMEGA))]


def one_row_table(budget=800):
    memo, out = {}, {}
    for name, g in BASES:
        p = qp.blp_of(qp.ps(g))
        n = len(p[0])
        rows = {}
        for k in (1, 2):
            for pre in itertools.combinations(range(n + 1), k):
                s = pre + (n + 1, n + 2)
                q = with_rows(p, s, 1)
                if B.is_blp(q):
                    rows[str(s)] = rank_str(q, memo, budget)
        out[name] = rows
    return out


def limits_over_S(budget=200000):
    memo, out = {}, {}
    for name, g in BASES[1:5]:
        p = qp.blp_of(qp.ps(g))
        n = len(p[0])
        q = with_rows(p, (n - 1, n, n + 1, n + 2), 1, (0, 1, 2, n + 1, n + 2, n + 3), 3)
        assert B.is_blp(q) and B.case(q) == "limit"
        out[name] = [rank_str(B.E(q, m), memo, budget, cap=400) for m in (0, 1, 2)]
    return out


def main():
    out = {
        "what": "canonical patterns extended by one short row; limits over the row S",
        "proposition_S (ordinals of size <= 7)": proposition_S(7),
        "rank of p_g + one short row": one_row_table(),
        "E(0), E(1), E(2) of p_g + S + limit row": limits_over_S(),
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
