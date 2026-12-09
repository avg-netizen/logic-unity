"""A-R04.  Does Qi's lower bound need I3, or only a Dougherty-Jech embedding algebra?

Qi's Theorem 2.25 (a realization of a pattern forces many critical points) is proved by
induction on a well-founded order whose well-foundedness he takes from a theorem about
elementary embeddings (his Lemma 2.27 = Dougherty II, Theorem 2.2, a Laver-Steel type
statement), and uses a counting lemma (his Lemma 2.5 = Dougherty I, Lemma 2).  This file
checks, in the Laver tables and in the computable part of the canonical embedding algebra,
the two replacements proved in notes/A-R04.md:

 FLS  (finite Laver-Steel).  In A_n, a * b > a whenever a is not the identity 2^n.  Hence a
      chain a_0, a_1 = a_0 * b_0, a_2 = a_1 * b_1, ... of elements none of which is the
      identity class at level n has fewer than 2^n terms: in an embedding algebra, an
      application chain cannot keep its critical points below gamma_n for 2^n steps.

 LIN  (linedness forces critical points).  If c < t_0 < ... < t_m are critical points and
      for each i some embedding has critical point c, sends c to t_(i-1) and t_(i-1) to
      t_i, then there are at least 2^m critical points in [c, t_m).  In the canonical
      algebra every natural number is a critical point, so t_m - c >= 2^m.

and reports the "linedness spectrum" of the computable part, together with the base
facts Qi starts from (the critical sequence of j, his Lemma 3.4, and the first identities
of his Lemma 3.1 as far as the tables decide them).
"""
from __future__ import annotations

import json
import sys

import embedding_algebra as ea
from laver import terms, show, table


def fls_holds(n: int) -> bool:
    T = table(n)
    N = 1 << n
    return all(T[a][b] > a for a in range(1, N) for b in range(1, N + 1))


def longest_application_chain(n: int) -> int:
    """Longest chain a_0, a_0*b_0, ... inside {1..2^n - 1} (non-identity classes of A_n)."""
    T = table(n)
    N = 1 << n
    best = [1] * (N + 1)
    for a in range(N - 1, 0, -1):
        nxt = {T[a][b] for b in range(1, N + 1)} - {N}
        best[a] = 1 + max((best[x] for x in nxt), default=0)
    return max(best[1:N])


def doubling_holds(n: int, k: int) -> bool:
    """Is x -> 2^k x a homomorphism A_(n-k) -> A_n?  (Not in general: see the note.)"""
    T, S = table(n), table(n - k)
    K = 1 << k
    return all(T[K * x][K * y] == K * S[x][y]
               for x in range(1, (1 << (n - k)) + 1) for y in range(1, (1 << (n - k)) + 1))


def sharp_witnesses(M: int):
    """For a = j_(2^k - 1): (k, crit a, a(gamma_0), a(gamma_k)).  The guess
    a(gamma_k) = gamma_2k holds for k = 1, 2, 4, 8 and FAILS for k = 3 (value undecided by
    the tables, hence at least M - 1)."""
    rows = []
    for k in range(1, (M - 1) // 2 + 1):
        t = ea.left_power((1 << k) - 1) if k <= 8 else None
        if t is None:
            break
        rows.append((k, ea.cr(t, M), ea.e(t, 0, M), ea.e(t, k, M)))
    return rows


def arrows(M: int, max_size: int, max_power: int):
    """All decided facts  a : c -> x -> y  (crit a = c, a(c) = x, a(x) = y) for terms a of
    at most max_size leaves and left powers j_m, m <= max_power."""
    T = [t for s in range(1, max_size + 1) for t in terms(s)]
    T += [ea.left_power(m) for m in range(1, max_power + 1)]
    out = {}
    for t in dict.fromkeys(T):
        c = ea.cr(t, M)
        if c is None:
            continue
        x = ea.e(t, c, M)
        if x is None:
            continue
        y = ea.e(t, x, M)
        if y is None:
            continue
        out.setdefault((c, x, y), t)
    return out


def linedness(arr):
    """For each (c, t0, tm): the largest m such that (c, t0, tm) is m-lined using the
    decided arrows."""
    by_c = {}
    for (c, x, y) in arr:
        by_c.setdefault(c, []).append((x, y))
    best = {}
    for c, edges in by_c.items():
        nodes = sorted({v for e in edges for v in e})
        for start in nodes:
            dist = {start: 0}
            for v in nodes:                       # edges go upward, so one pass in order
                if v in dist:
                    for (x, y) in edges:
                        if x == v and dist.get(y, -1) < dist[v] + 1:
                            dist[y] = dist[v] + 1
            for end, m in dist.items():
                if m >= 1:
                    best[(c, start, end)] = m
    return best


def main(M: int = 16, max_size: int = 7, max_power: int = 64):
    arr = arrows(M, max_size, max_power)
    lin = linedness(arr)
    lin_ok = all(end - c >= 2 ** m for (c, start, end), m in lin.items())
    tight = sorted((c, s, e, m) for (c, s, e), m in lin.items() if e - c == 2 ** m)
    top = {}
    for (c, s, e), m in lin.items():
        if m > top.get(m, (None, 10 ** 9))[1] if False else True:
            cur = top.get(m)
            if cur is None or e < cur[2]:
                top[m] = (c, s, e)

    j = "x"
    j11, j7, j3 = ea.left_power(11), ea.left_power(7), ea.left_power(3)
    val = lambda t, k: ea.e(t, k, M)
    base = {
        "critical_sequence_of_j (kappa_0..kappa_3 as gamma-indices)": [ea.cr(j, M), val(j, 0), val(j, 1), val(j, 2)],
        "Lemma 3.4, n=2: j_(2)(j) = j_3 sends kappa_0 -> kappa_2 -> kappa_3": [ea.cr(j3, M), val(j3, 0), val(j3, 2)],
        "Lemma 3.1: j_11 has crit kappa_0 and sends kappa_0 -> kappa_2, kappa_1 -> kappa_3": [ea.cr(j11, M), val(j11, 0), val(j11, 1)],
        "Lemma 3.1: j_11(kappa_2) and j_7(kappa_2) (None = undecided by A_%d)" % M: [val(j11, 2), val(j7, 2)],
        "zero pattern: (kappa_0, kappa_1, kappa_3) is 2-lined, witnesses j and j_3": lin.get((0, 1, 4)),
    }
    out = {
        "what": "replacements for the two set-theoretic inputs of Qi's Theorem 2.25, checked",
        "FLS: a*b > a for non-identity a, exhaustively for n <=": 9,
        "FLS_ok": all(fls_holds(n) for n in range(0, 10)),
        "longest_application_chain_among_non_identity_classes": {n: longest_application_chain(n) for n in range(1, 10)},
        "arrows_found": len(arr),
        "lined_triples_found": len(lin),
        "LIN: end - c >= 2^m for every lined triple": lin_ok,
        "max_linedness_found": max(lin.values()),
        "least_end_for_each_m (c, t_0, t_m)": {m: top[m] for m in sorted(top)},
        "tight_triples (c, t_0, t_m, m) with t_m - c = 2^m": tight[:12],
        "doubling_x->2^k.x_is_a_homomorphism (n: [k=1..n-1])": {n: [doubling_holds(n, k) for k in range(1, n)] for n in range(2, 10)},
        "sharp_witnesses (k, crit, a(gamma_0), a(gamma_k)) for a = j_(2^k - 1)": sharp_witnesses(M),
        "base_facts": base,
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:4]])
