"""Track C experiments.  All finite, exact integer arithmetic.

T_{q,r}(n) = n/2 (n even), (q n + r)/2 (n odd), q odd, r odd.  Collatz is (q, r) = (3, 1).

E1  no-go witnesses: potentials  V(n) = log n + phi(n mod M)  cannot decrease along orbits.
E2  discrimination battery: 3n+1 against 3n-1, 5n+1, 7n+1 -- same local statistics,
    different truth.  A candidate invariant must tell them apart.
E3  residue sieve: classes mod 2^k not yet shown to descend (survivors), and the 3-adic
    memory lemma  T^k(n) mod 3^a  depends only on the parity vector.
E4  two trees: an odd step is the unique child in the base-3/2 tree, an even step is the
    parent in the base-2 tree.
"""
from __future__ import annotations

import json
import math
import sys
from fractions import Fraction


def T(n, q=3, r=1):
    return n // 2 if n % 2 == 0 else (q * n + r) // 2


# ---------------------------------------------------------------------------------------
# E1
def nogo_periodic(M_values=(2, 3, 6, 12, 36, 97, 2 ** 10 * 3 ** 5), k=40):
    """For each modulus M: n0 = M * 2^k - 1.  Then T^j(n0) = M * 3^j * 2^(k-j) - 1 for
    j <= k, so every iterate is = -1 mod M and the orbit increases for k steps.  Any
    V(n) = log n + phi(n mod M) therefore increases along k consecutive steps.
    Second family: shadows of the cycle (-5, -7, -10) of T on the negative integers."""
    rows = []
    for M in M_values:
        n = M * 2 ** k - 1
        ok_res, ok_up = True, True
        x = n
        for j in range(k):
            y = T(x)
            ok_res &= (x % M == (M - 1) % M)
            ok_up &= (y > x)
            assert y == M * 3 ** (j + 1) * 2 ** (k - j - 1) - 1
            x = y
        # shadow of the negative cycle -5 -> -7 -> -10 -> -5 (growth 9/8 per turn)
        turns = k // 3
        z = M * 2 ** k - 5
        ok_cyc = True
        z0 = z
        for t in range(turns):
            a, b, c = z, T(z), T(T(z))
            ok_cyc &= (a % M, b % M, c % M) == ((-5) % M, (-7) % M, (-10) % M)
            z = T(c)
        rows.append({
            "M": M, "k": k,
            "minus_one_shadow_residue_constant": ok_res,
            "minus_one_shadow_strictly_increasing_for_k_steps": ok_up,
            "minus_five_cycle_shadow_residues_periodic_for_turns": turns if ok_cyc else False,
            "minus_five_shadow_growth_log2": round(math.log2(z / z0), 3),
        })
    return rows


# ---------------------------------------------------------------------------------------
# E2
def cycles(q, r, limit=10 ** 5, max_steps=2000, blowup=10 ** 30):
    """Cycles of T_{q,r} met by orbits of 1..limit; count of orbits that exceed `blowup`."""
    found = {}
    escaped = 0
    to_cycle = 0
    for n0 in range(1, limit + 1):
        x = n0
        seen_steps = 0
        slow = x
        # Brent-free simple approach: iterate until below a visited threshold or blowup
        path = set()
        while True:
            if x > blowup:
                escaped += 1
                break
            if x in path:
                # cycle: canonical representative = its minimum
                c = [x]
                y = T(x, q, r)
                while y != x:
                    c.append(y)
                    y = T(y, q, r)
                found.setdefault(min(c), len(c))
                to_cycle += 1
                break
            path.add(x)
            x = T(x, q, r)
            seen_steps += 1
            if seen_steps > max_steps:
                escaped += 1
                break
    return {"cycles_min_element_to_length": found, "orbits_ending_in_a_cycle": to_cycle,
            "orbits_exceeding_blowup_or_step_cap": escaped}


def descent_fraction(q, r, limit=10 ** 5, max_steps=1000):
    """Fraction of 1 < n <= limit whose orbit drops below n within max_steps."""
    hit = 0
    for n0 in range(2, limit + 1):
        x = n0
        for _ in range(max_steps):
            x = T(x, q, r)
            if x < n0:
                hit += 1
                break
    return hit / (limit - 1)


def discrimination(limit=10 ** 5):
    rows = []
    for q, r in [(3, 1), (3, -1), (5, 1), (7, 1), (3, 5)]:
        drift = 0.5 * math.log2(q / 2) + 0.5 * math.log2(1 / 2)  # mean log2 change per step
        c = cycles(q, r, limit=min(limit, 3 * 10 ** 4))
        rows.append({
            "map": "(%dn%+d)/2" % (q, r),
            "mean_log2_drift_per_step": round(drift, 4),
            "fraction_descending_below_start": round(descent_fraction(q, r, limit=min(limit, 3 * 10 ** 4)), 5),
            **c,
        })
    return rows


# ---------------------------------------------------------------------------------------
# E3
def survivors(kmax=60):
    """Parity vectors of length k all of whose prefixes fail to certify descent.
    A prefix of length j with a odd steps certifies descent for all large n in the class iff
    3^a < 2^j.  Count by dynamic programming over (j, a).  Returns list of (k, count, log2
    count / k)."""
    out = []
    cur = {0: 1}
    for j in range(1, kmax + 1):
        nxt = {}
        for a, c in cur.items():
            for a2 in (a, a + 1):
                if 3 ** a2 > 2 ** j:  # not yet descending
                    nxt[a2] = nxt.get(a2, 0) + c
        cur = nxt
        tot = sum(cur.values())
        out.append((j, tot, round(math.log2(tot) / j, 4) if tot else None))
    return out


def three_adic_memory(k=12, samples=200):
    """T^k(n) = (3^a n + c)/2^k with a, c fixed by the parity vector (= by n mod 2^k), so
    T^k(n) = c * 2^(-k) mod 3^a for every n in the class: the 3-adic residue of the image is
    produced by the 2-adic residue of the source and is independent of everything else."""
    ok = True
    for res in range(1, 2 ** k, max(1, 2 ** k // samples)):
        a = 0
        x = res
        for _ in range(k):
            if x % 2:
                a += 1
            x = T(x)
        if a == 0:
            continue
        mod = 3 ** a
        vals = {(pow(T_iter(res + t * 2 ** k, k), 1, mod)) for t in range(0, 40)}
        ok &= len(vals) == 1
    return ok


def T_iter(n, k):
    for _ in range(k):
        n = T(n)
    return n


# ---------------------------------------------------------------------------------------
# E4
def two_trees(limit=10 ** 5):
    """Base-3/2 (Akiyama-Frougny-Sakarovitch) tree on N: children of m are (3m + a)/2 for
    a in {0,1,2} with a = m mod 2, parent of n is floor(2n/3).  Check: for odd n the only
    child is T(n); for even n the binary parent is T(n)."""
    ok_child, ok_parent = True, True
    for n in range(1, limit + 1):
        if n % 2:
            kids = [(3 * n + a) // 2 for a in (0, 1, 2) if (3 * n + a) % 2 == 0]
            ok_child &= kids == [T(n)]
            ok_parent &= (2 * T(n)) // 3 == n
        else:
            ok_parent &= T(n) == n // 2
    # depth in the 3/2 tree vs log_{3/2}
    def depth32(n):
        d = 0
        while n > 0:
            n = (2 * n) // 3
            d += 1
        return d
    dev = [depth32(n) - math.log(n, 1.5) for n in range(1, 5000)]
    return {"odd_step_is_unique_3/2_child": ok_child, "parent_identities": ok_parent,
            "depth32_minus_log_range": [round(min(dev), 3), round(max(dev), 3)]}


def main():
    out = {
        "E1_nogo_periodic_potentials": nogo_periodic(),
        "E2_discrimination": discrimination(),
        "E3_survivors_sample": [s for s in survivors(60) if s[0] in (5, 10, 20, 30, 40, 50, 60)],
        "E3_three_adic_memory_ok": three_adic_memory(),
        "E4_two_trees": two_trees(),
    }
    json.dump(out, sys.stdout, indent=1, default=str)
    print()


if __name__ == "__main__":
    main()
