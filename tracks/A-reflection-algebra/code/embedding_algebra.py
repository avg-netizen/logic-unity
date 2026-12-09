"""A-E3 (round 2).  The canonical Dougherty-Jech embedding algebra, as far as it can be computed.

Dougherty-Jech 1997 (arXiv math/9209202), Section 7: writing [a]_m for the value of a
one-generator term a in the Laver table A_m (elements 0..2^m - 1, 0 the identity), put

    e_a(k) = the largest m with [a . 2^k]_m = 0,
    cr(a)  = the largest m with [a]_m = 0.

If A_infinity is free these are total, e_a is a strictly increasing map of omega with critical
point cr(a), and a -> e_a is an embedding algebra: cr(ab) = e_a(cr(b)) and
e_ab(e_a(k)) = e_a(e_b(k)).  Whether they are total is the open problem.  What is computed
here is the part decided by the tables A_m with m <= M: a value is reported when some
m <= M already has [a . 2^k]_m != 0, and is "undecided (>= M)" otherwise.  Every reported
value and every checked identity is an unconditional finite fact.

Laver tables are stored row by row up to the row's period, so M around 20 is cheap.
"""
from __future__ import annotations

import json
import sys
from functools import lru_cache

from laver import terms, show


@lru_cache(maxsize=None)
def rows(n: int):
    """Compressed A_n on {1..2^n}: rows[a] = (a*1, ..., a*p) with p the period of row a."""
    N = 1 << n
    R = [None] * (N + 1)
    for a in range(N - 1, 0, -1):
        up = a + 1
        r = [up]
        while r[-1] != N:
            rx = R[r[-1]]
            r.append(rx[(up - 1) % len(rx)])
        R[a] = r
    return R


def mul(n: int, a: int, b: int) -> int:
    N = 1 << n
    if a == N:
        return b
    r = rows(n)[a]
    return r[(b - 1) % len(r)]


def ev(term, n: int) -> int:
    """[term]_n in {1..2^n}, with 2^n standing for 0 (the identity)."""
    if term == "x":
        return 1  # in A_0 the single element 1 = 2^0 is the identity
    return mul(n, ev(term[0], n), ev(term[1], n))


def is_zero(n: int, v: int) -> bool:
    return v == (1 << n)


def cr(term, M: int):
    """Largest m with [term]_m = 0, or None if zero for all m <= M."""
    for m in range(0, M + 1):
        if not is_zero(m, ev(term, m)):
            return m - 1
    return None


def e(term, k: int, M: int):
    """e_term(k), or None if undecided by tables up to M."""
    for m in range(0, M + 1):
        if m <= k:
            continue  # 2^k = 0 in A_m, and a . 0 = 0
        v = mul(m, ev(term, m), 1 << k)
        if not is_zero(m, v):
            return m - 1
    return None


def left_power(m: int):
    """The term for the integer m: 1, 1.1, (1.1).1, ..."""
    t = "x"
    for _ in range(m - 1):
        t = (t, "x")
    return t


def main(M: int = 18, max_size: int = 5, kmax: int = 6):
    period_row1 = {n: len(rows(n)[1]) for n in range(1, M + 1)}
    row_stats = {n: {"rows": (1 << n) - 1, "stored_entries": sum(len(r) for r in rows(n)[1:(1 << n)])}
                 for n in (8, 12, 16, M)}

    T = [t for s in range(1, max_size + 1) for t in terms(s)]
    E = {t: [e(t, k, M) for k in range(kmax + 1)] for t in T}
    CR = {t: cr(t, M) for t in T}

    checks = {"increasing": 0, "e_ge_id": 0, "crit_is_least_moved": 0,
              "crit_law": 0, "conjugacy_on_critical_points": 0, "violations": []}
    for t in T:
        vals = E[t]
        for k in range(kmax):
            if vals[k] is not None and vals[k + 1] is not None:
                checks["increasing"] += 1
                if not vals[k] < vals[k + 1]:
                    checks["violations"].append(("increasing", show(t), k))
        for k in range(kmax + 1):
            if vals[k] is not None:
                checks["e_ge_id"] += 1
                if vals[k] < k:
                    checks["violations"].append(("ge", show(t), k))
        c = CR[t]
        if c is not None and c <= kmax and all(v is not None for v in vals[:c + 1]):
            checks["crit_is_least_moved"] += 1
            if not (all(vals[k] == k for k in range(c)) and vals[c] > c):
                checks["violations"].append(("crit", show(t), c))
    small = [t for s in range(1, 4) for t in terms(s)]
    for a in small:
        for b in small:
            ab = (a, b)
            cb = cr(b, M)
            if cb is not None and cb <= kmax:
                lhs, rhs = cr(ab, M), e(a, cb, M)
                if lhs is not None and rhs is not None:
                    checks["crit_law"] += 1
                    if lhs != rhs:
                        checks["violations"].append(("critlaw", show(a), show(b)))
            for k in range(kmax + 1):
                ea_k, eb_k = e(a, k, M), e(b, k, M)
                if ea_k is None or eb_k is None:
                    continue
                lhs = e(ab, ea_k, M)
                rhs = e(a, eb_k, M)
                if lhs is not None and rhs is not None:
                    checks["conjugacy_on_critical_points"] += 1
                    if lhs != rhs:
                        checks["violations"].append(("conj", show(a), show(b), k))

    # Proposition 8.3: cr(j_m) = gamma_{v2(m)}; in the canonical algebra gamma_k = k
    v2 = lambda m: (m & -m).bit_length() - 1
    prop83 = all(cr(left_power(m), M) == v2(m) for m in range(1, 65))

    named = {
        "j": "x",
        "jj": ("x", "x"),
        "(jj)j": (("x", "x"), "x"),
        "j(jj)": ("x", ("x", "x")),
        "j_4": left_power(4),
        "j_8": left_power(8),
    }
    table = {name: {"cr": cr(t, M), "e": ["undecided" if v is None else v for v in [e(t, k, M) for k in range(kmax + 1)]]}
             for name, t in named.items()}
    # critical sequence of j: kappa_0 = cr(j), kappa_(n+1) = e_j(kappa_n)
    kappa = [cr("x", M)]
    while kappa[-1] is not None and len(kappa) < 8:
        kappa.append(e("x", kappa[-1], M))

    out = {
        "what": "canonical Dougherty-Jech embedding algebra, the part decided by A_m, m <= %d" % M,
        "M": M,
        "period_of_row_1": period_row1,
        "compressed_table_sizes": row_stats,
        "named_elements": table,
        "critical_sequence_of_j": ["undecided" if v is None else v for v in kappa],
        "prop_8_3_cr(j_m)=v2(m)_for_m_le_64": prop83,
        "axiom_checks_counts": {k: v for k, v in checks.items() if k != "violations"},
        "violations": checks["violations"],
        "terms_checked": len(T),
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:4]])
