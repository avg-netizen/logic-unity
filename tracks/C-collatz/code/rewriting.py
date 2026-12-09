"""C-R02.  The Yolcu-Aaronson-Heule mixed-base rewriting system T for the Collatz map, and
constraints on termination proofs for it.

Source: E. Yolcu, S. Aaronson, M. Heule, "An automated approach to the Collatz conjecture"
(arXiv 2105.14697), Section 3.2.  Symbols: f, t binary digits 0, 1; 0, 1, 2 ternary digits;
'<' the left end marker (standing for the leading digit 1); '>' the right end marker.
A string < w > has the value obtained by reading w left to right: f: x -> 2x, t: x -> 2x+1,
0/1/2: x -> 3x + digit, starting from 1.  Termination of T is equivalent to the Collatz
conjecture (their Theorem 3.17).

What this file establishes, all by exact finite computation:

 1. every rule either preserves the value (the nine auxiliary rules) or applies the Collatz
    map T(n) (the two dynamic rules);
 2. PARIKH CYCLES: the changes the rules make to the symbol counts satisfy a positive
    integer relation involving every rule.  Hence no potential depending only on how many
    of each digit a string contains -- with values in any well-order, of any functional
    form -- can decrease strictly under any rule while not increasing under the others
    (Theorem P in notes/C-R02.md);
 3. DIMENSION ONE: no affine interpretation x -> m x + v over the naturals orients all
    eleven rules weakly and one strictly, in any of the proof modes used in the paper
    (z3, unbounded integers; a hand proof of the main case is in the note);
 4. STRUCTURED SEGMENTS: closed-form derivations along the orbit of 2^(p+1) - 1, the
    rewriting form of the ascending "shadow" orbits of lemma C-L1.
"""
from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction

RULES = [
    ("f>", ">"), ("t>", "2>"),                                  # dynamic: n/2, (3n+1)/2
    ("f0", "0f"), ("f1", "0t"), ("f2", "1f"),                   # auxiliary A
    ("t0", "1t"), ("t1", "2f"), ("t2", "2t"),
    ("<0", "<t"), ("<1", "<ff"), ("<2", "<ft"),                 # auxiliary B
]
DYNAMIC = {0, 1}
DIGITS = "ft012"


def value(s: str) -> int:
    assert s[0] == "<" and s[-1] == ">"
    x = 1
    for ch in s[1:-1]:
        x = {"f": 2 * x, "t": 2 * x + 1, "0": 3 * x, "1": 3 * x + 1, "2": 3 * x + 2}[ch]
    return x


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def successors(s: str):
    for i, (l, r) in enumerate(RULES):
        start = 0
        while True:
            k = s.find(l, start)
            if k < 0:
                break
            yield i, s[:k] + r + s[k + len(l):]
            start = k + 1


def rules_respect_values(max_len: int = 7) -> bool:
    for n in range(0, max_len + 1):
        for w in itertools.product(DIGITS, repeat=n):
            s = "<" + "".join(w) + ">"
            v = value(s)
            for i, t in successors(s):
                if value(t) != (T(v) if i in DYNAMIC else v):
                    return False
    return True


def normalize(s: str, allowed=None, limit: int = 10 ** 6) -> tuple[str, list[int]]:
    """Rewrite with the first applicable rule (leftmost occurrence) among `allowed` until
    none applies.  Returns the normal form and the list of rule indices used."""
    used = []
    for _ in range(limit):
        for i, (l, r) in enumerate(RULES):
            if allowed is not None and i not in allowed:
                continue
            k = s.find(l)
            if k >= 0:
                s = s[:k] + r + s[k + len(l):]
                used.append(i)
                break
        else:
            return s, used
    raise RuntimeError("limit")


def derives(src: str, dst: str, allowed, limit: int = 200000) -> bool:
    """Is dst reachable from src using only the rules in `allowed`?  Breadth-first."""
    seen = {src}
    frontier = [src]
    while frontier and len(seen) < limit:
        nxt = []
        for s in frontier:
            if s == dst:
                return True
            for i, t in successors(s):
                if i in allowed and t not in seen and len(t) <= len(dst) + len(src):
                    seen.add(t)
                    nxt.append(t)
        frontier = nxt
    return dst in seen


# ---------------------------------------------------------------------------------------
# Parikh cycles
def parikh_delta(i: int):
    l, r = RULES[i]
    return tuple(r.count(c) - l.count(c) for c in DIGITS)


def parikh_cycle():
    """A positive integer vector lam with sum_i lam_i * delta_i = 0 over the nine rules
    whose delta is nonzero; None if there is none with entries <= 6."""
    idx = [i for i in range(len(RULES)) if any(parikh_delta(i))]
    deltas = [parikh_delta(i) for i in idx]
    for total in range(len(idx), 40):
        for lam in itertools.product(range(1, 7), repeat=len(idx)):
            if sum(lam) != total:
                continue
            if all(sum(l * d[k] for l, d in zip(lam, deltas)) == 0 for k in range(len(DIGITS))):
                return dict(zip(idx, lam))
    return None


def execute_cycle(cycle) -> dict:
    """Exhibit strings realizing the cycle: for each rule in turn a string with the current
    symbol counts in which the rule applies.  Position-blind potentials see only the
    counts, so this is a closed walk for them."""
    counts = {c: 8 for c in DIGITS}          # plenty of every digit
    start = dict(counts)
    walk = []
    for i, mult in sorted(cycle.items()):
        l, r = RULES[i]
        for _ in range(mult):
            core = l.strip("<>")
            rest = dict(counts)
            for c in core:
                rest[c] -= 1
            assert all(v >= 0 for v in rest.values())
            filler = "".join(c * rest[c] for c in DIGITS)
            if l.startswith("<"):
                s = "<" + core + filler + ">"
            elif l.endswith(">"):
                s = "<" + filler + core + ">"
            else:
                s = "<" + filler[:3] + core + filler[3:] + ">"
            t = s.replace(l, r, 1)
            assert (i, t) in set(successors(s))
            for c in DIGITS:
                counts[c] += r.count(c) - l.count(c)
            assert {c: t.count(c) for c in DIGITS} == counts
            walk.append(RULES[i][0] + "->" + RULES[i][1])
    return {"returns_to_start_counts": counts == start, "steps": len(walk)}


# ---------------------------------------------------------------------------------------
# Dimension one (z3)
def _comp(word, m, v):
    M, V = 1, 0
    for s in reversed(word):
        M, V = m[s] * M, m[s] * V + v[s]
    return M, V


def dimension_one(rules, min_slope: int, strict: int, timeout_ms: int = 120000) -> str:
    """Is there an affine interpretation [s](x) = m_s x + v_s over N, slopes >= min_slope,
    with every rule weakly decreasing as a function and rule `strict` strictly?"""
    import z3
    syms = "ft012<>"
    m = {s: z3.Int("m" + s) for s in syms}
    v = {s: z3.Int("v" + s) for s in syms}
    S = z3.Solver()
    S.set("timeout", timeout_ms)
    for s in syms:
        S.add(m[s] >= min_slope, v[s] >= 0)
    for i, (l, r) in enumerate(rules):
        Ml, Vl = _comp(l, m, v)
        Mr, Vr = _comp(r, m, v)
        S.add(Ml >= Mr)
        S.add(Vl > Vr if i == strict else Vl >= Vr)
    return str(S.check())


def dimension_one_report():
    rev = [(l[::-1], r[::-1]) for l, r in RULES]
    drop = {}
    for d in RULES:
        sub = [r for r in RULES if r != d]
        drop[d[0] + "->" + d[1]] = [sub[i][0] + "->" + sub[i][1] for i in range(10)
                                    if dimension_one(sub, 1, i, 30000) == "sat"]
    return {
        "after_deleting_one_rule_strictly_orientable_rules_extended": drop,
        "extended_monotone_T": [dimension_one(RULES, 1, i) for i in range(11)],
        "extended_monotone_T_reversed": [dimension_one(rev, 1, i) for i in range(11)],
        "weakly_monotone_top_T_strict_B_rule": [dimension_one(RULES, 0, i) for i in (8, 9, 10)],
        "weakly_monotone_top_T_reversed_strict_D_rule": [dimension_one(rev, 0, i) for i in (0, 1)],
    }


# ---------------------------------------------------------------------------------------
# Structured segments of the orbit of 2^(p+1) - 1
def structured_segments(p_max: int = 9):
    """<t^p>  ->*  <2^p>  ->*  <f 2^p>  ->*  <1^p>,  and for p = 2r+1  ->*  <(01)^r>.
    Values: 2^(p+1)-1, 2*3^p-1, 3^(p+1)-1, (3^(p+1)-1)/2, (9^(r+1)-1)/8."""
    rows = []
    for p in range(1, p_max + 1):
        a, b, c, d = "<" + "t" * p + ">", "<" + "2" * p + ">", "<f" + "2" * p + ">", "<" + "1" * p + ">"
        ok = (value(a) == 2 ** (p + 1) - 1 and value(b) == 2 * 3 ** p - 1
              and value(c) == 3 ** (p + 1) - 1 and value(d) == (3 ** (p + 1) - 1) // 2)
        steps = {
            "t^p -> 2^p (rules t> -> 2>, t2 -> 2t)": derives(a, b, {1, 7}),
            "2^p -> f2^p (rules <2 -> <ft, t2 -> 2t, t> -> 2>)": derives(b, c, {10, 7, 1}),
            "f2^p -> 1^p (rules f2 -> 1f, f> -> >)": derives(c, d, {4, 0}),
        }
        if p % 2 == 1:
            r = (p - 1) // 2
            e = "<" + "01" * r + ">"
            ok = ok and value(e) == (9 ** (r + 1) - 1) // 8
            steps["1^p -> (01)^r (rules <1 -> <ff, f1 -> 0t, t1 -> 2f, f0 -> 0f, f2 -> 1f, f> -> >)"] = \
                derives(d, e, {9, 3, 6, 2, 4, 0}) if p <= 7 else "not run"
        rows.append({"p": p, "values_ok": ok, **steps})
    return rows


# ---------------------------------------------------------------------------------------
# A published interpretation, used to test the families (paper, Example 4.3: a dimension-2
# natural interpretation under which every rule of T except f1 -> 0t decreases strictly).
YAH_EXAMPLE_4_3 = {
    "f": (((1, 1), (1, 0)), (0, 0)),
    "t": (((1, 3), (3, 4)), (1, 1)),
    "<": (((1, 5), (0, 0)), (0, 0)),
    ">": (((1, 0), (1, 0)), (1, 1)),
    "0": (((7, 2), (2, 5)), (2, 1)),
    "1": (((2, 1), (1, 1)), (1, 0)),
    "2": (((2, 2), (2, 4)), (0, 2)),
}


def interpret(s: str, interp, x=(0, 0)):
    """[s](x) for the leftmost symbol outermost."""
    for ch in reversed(s):
        (a, b), (c, d) = interp[ch][0]
        v = interp[ch][1]
        x = (a * x[0] + b * x[1] + v[0], c * x[0] + d * x[1] + v[1])
    return x


def published_interpretation_check(p_max: int = 10):
    I = YAH_EXAMPLE_4_3

    def gt(u, v):   # the strict order of natural matrix interpretations
        return u[0] > v[0] and u[1] >= v[1]

    # each of the ten rules decreases strictly at sample points; f1 -> 0t does not
    pts = [(a, b) for a in range(4) for b in range(4)]
    strict = {l + "->" + r: all(gt(interpret(l, I, x), interpret(r, I, x)) for x in pts) for l, r in RULES}
    chain = all(
        gt(interpret("<" + "t" * p + ">", I), interpret("<" + "2" * p + ">", I))
        and gt(interpret("<" + "2" * p + ">", I), interpret("<f" + "2" * p + ">", I))
        and gt(interpret("<f" + "2" * p + ">", I), interpret("<" + "1" * p + ">", I))
        for p in range(1, p_max + 1))
    M = lambda ch: I[ch][0]
    mul = lambda A, B: tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
    commuting_pairs = [a + b for a, b in itertools.combinations(DIGITS, 2) if mul(M(a), M(b)) == mul(M(b), M(a))]
    return {"rules_strict_at_sample_points": strict,
            "chain_t^p > 2^p > f2^p > 1^p_strict_for_p_le_%d" % p_max: chain,
            "first_values_of_the_chain_p=3": [interpret(w, I)[0] for w in ("<ttt>", "<222>", "<f222>", "<111>")],
            "digit_matrix_pairs_that_commute": commuting_pairs}


def main():
    cyc = parikh_cycle()
    out = {
        "what": "constraints on termination proofs for the Yolcu-Aaronson-Heule system T",
        "rules_respect_values_up_to_length_7": rules_respect_values(7),
        "parikh_deltas": {RULES[i][0] + "->" + RULES[i][1]: parikh_delta(i) for i in range(11)},
        "parikh_cycle_multiplicities": {RULES[i][0] + "->" + RULES[i][1]: k for i, k in cyc.items()},
        "parikh_cycle_executed": execute_cycle(cyc),
        "dimension_one": dimension_one_report(),
        "structured_segments": structured_segments(),
        "published_interpretation_check": published_interpretation_check(),
    }
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
