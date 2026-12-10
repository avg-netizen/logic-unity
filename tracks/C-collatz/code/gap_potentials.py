"""C-R06.  Gap-constrained subword counts: the potentials behind triangular interpretations
with diagonal entries 0 or 1, as a linear programme.

For an upper triangular interpretation with non-negative entries and diagonal in {0, 1}
(first and last diagonal entries 1 for every symbol), the potential V(w) = D_w[1][d+1] is a
sum over runs of the associated automaton.  Grouping runs by the states they visit,

    V(w) = sum over chains of  weight * N_m(w),

where a *monomial* m = (a_1, A_1, a_2, ..., A_(k-1), a_k), k <= d, has letters a_i and
letter sets A_i, and N_m(w) counts the position tuples p_1 < ... < p_k with w[p_i] = a_i
and every letter strictly between p_i and p_(i+1) in A_i.  Conversely every non-negative
combination of the N_m of degree <= d is such a potential.  Call this cone K_d.

"Semantic" orientation: V(u l v) >= V(u r v) for every rule and all contexts u, v, with
V(u l v) >= V(u r v) + 1 for the chosen rule.  Entrywise orientation of the matrices implies
it.  For fixed d and a finite set of contexts this is a linear programme in the weights;
if it is infeasible, no potential in K_d -- hence no interpretation of dimension d in the
class, with rational or real entries -- orients T that way.

This file does d = 2 (degree <= 2):  V(w) = sum_p c[w_p] + sum_{p<q} g[w_p, G(p,q), w_q],
where G(p, q) is the set of letters strictly between and g(a, G, b) = sum of the weights of
the monomials (a, A, b) with A containing G.  Non-negativity of the weights is the Moebius
condition  sum_{H >= G} (-1)^|H - G| g(a, H, b) >= 0.

STATUS (C-R06): exploratory.  With contexts of length <= 1 the programme is feasible for
every rule, which shows only that short contexts are not enough; the run with contexts of
length <= 2 was stopped unfinished.  Superseded by orbit_certificates.py, which settles
degree 2 (and more) by explicit derivations.  Kept as the definition of the programme.
"""
from __future__ import annotations

import itertools
import json
import sys
from collections import Counter

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from rewriting import RULES

SYM = "ft012<>"
IDX = {s: i for i, s in enumerate(SYM)}
NS = len(SYM)
NG = 1 << NS


def stats(w):
    """Counter over variables: ('c', a) and ('g', a, G, b)."""
    out = Counter()
    n = len(w)
    for p in range(n):
        out[("c", w[p])] += 1
        G = 0
        for q in range(p + 1, n):
            out[("g", w[p], G, w[q])] += 1
            G |= 1 << w[q]
    return out


def var_index(v):
    if v[0] == "c":
        return v[1]
    return NS + (v[1] * NG + v[2]) * NS + v[3]


NVAR = NS + NS * NG * NS


def enc(s):
    return tuple(IDX[ch] for ch in s)


def contexts(maxlen):
    out = []
    for n in range(maxlen + 1):
        out.extend(itertools.product(range(NS), repeat=n))
    return out


def moebius_rows():
    rows, cols, vals = [], [], []
    r = 0
    for a in range(NS):
        for b in range(NS):
            for G in range(NG):
                rest = (NG - 1) ^ G
                H = rest
                while True:                       # all H superset of G: G | sub, sub subset of rest
                    sub = H
                    sign = -1 if bin(sub).count("1") % 2 else 1
                    rows.append(r); cols.append(var_index(("g", a, G | sub, b))); vals.append(sign)
                    if H == 0:
                        break
                    H = (H - 1) & rest
                r += 1
    return rows, cols, vals, r


def build(strict, ctx_len, strict_all_contexts=True):
    """Rows A x >= b.  Returns (A, b, labels)."""
    rows, cols, vals, nrow = moebius_rows()
    b = [0.0] * nrow
    labels = [("moebius",)] * nrow
    ctxs = contexts(ctx_len)
    for ri, (l, r) in enumerate(RULES):
        L, R = enc(l), enc(r)
        for u in ctxs:
            for v in ctxs:
                d = stats(u + L + v)
                d.subtract(stats(u + R + v))
                for k, x in d.items():
                    if x:
                        rows.append(nrow); cols.append(var_index(k)); vals.append(x)
                need = 1.0 if ri == strict and (strict_all_contexts or (not u and not v)) else 0.0
                b.append(need)
                labels.append((ri, u, v))
                nrow += 1
    A = csr_matrix((vals, (rows, cols)), shape=(nrow, NVAR), dtype=float)
    return A, np.array(b), labels


def solve(strict, ctx_len, strict_all_contexts=True):
    A, b, labels = build(strict, ctx_len, strict_all_contexts)
    # variables: c >= 0, g free (their sign is governed by the Moebius rows; g >= 0 follows)
    bounds = [(0, None)] * NS + [(0, None)] * (NVAR - NS)
    res = linprog(np.zeros(NVAR), A_ub=-A, b_ub=-b, bounds=bounds, method="highs")
    return res, labels


if __name__ == "__main__":
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    out = {}
    for i, (l, r) in enumerate(RULES):
        res, labels = solve(i, L)
        out[l + "->" + r] = {0: "feasible", 2: "infeasible"}.get(res.status, "status %d" % res.status)
        print(l + "->" + r, out[l + "->" + r], "rows", len(labels), flush=True)
