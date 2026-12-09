"""C-R04.  Is the sieve optimal among case analyses on the bits of n?

Model.  A *certified cube* is a subcube Q of {0,1}^k (some bits of n fixed, the others
free) together with one step index i such that T^i(n) < n for every n in Q with n >= 2.
A case analysis on the input bits whose every case ends by pointing at one violated
assertion "T^i(n) >= n" is a partition of [2, 2^k) into certified cubes.  The residue
sieve is one such partition, with N_k cubes, all of them fixing a prefix of low bits.

This script computes, exactly, the least number of certified cubes that *cover* [2, 2^k)
(overlaps allowed, any bits fixed, any witness step up to the maximal dropping time), by
integer programming over the maximal certified cubes.  A cover is weaker than a partition,
so this is a lower bound for every case analysis of the kind described.
"""
from __future__ import annotations

import json
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

import desc_cnf as D


def masks(k):
    J, _ = D.brute(k)
    full = (1 << (J + 1)) - 2                      # bits 1..J
    out = []
    for n in range(1 << k):
        if n < 2:
            out.append(full)
            continue
        m, x = 0, n
        for i in range(1, J + 1):
            x = D.T(x)
            if x < n:
                m |= 1 << i
        out.append(m)
    return J, out


def certified_cubes(k, pt):
    """mask[c] for every cube c, coded in base 3 (digit 0/1 fixed, 2 free), lowest bit first."""
    n3 = 3 ** k
    mask = [0] * n3
    pow3 = [3 ** i for i in range(k)]
    for c in range(n3):
        # find the lowest free digit
        t, i = c, 0
        free = -1
        val = 0
        while i < k:
            d = t % 3
            if d == 2:
                free = i
                break
            val |= d << i
            t //= 3
            i += 1
        if free < 0:
            mask[c] = pt[val]
        else:
            base = c - 2 * pow3[free]
            mask[c] = mask[base] & mask[base + pow3[free]]
    return mask, pow3


def members(c, k):
    fixed, free = 0, []
    for i in range(k):
        d = c % 3
        c //= 3
        if d == 2:
            free.append(i)
        else:
            fixed |= d << i
    out = []
    for s in range(1 << len(free)):
        v = fixed
        for j, i in enumerate(free):
            if (s >> j) & 1:
                v |= 1 << i
        out.append(v)
    return out


def min_cover(k, time_limit=600):
    J, pt = masks(k)
    mask, pow3 = certified_cubes(k, pt)
    n3 = 3 ** k
    maximal = []
    for c in range(n3):
        if not mask[c]:
            continue
        t, ok = c, True
        for i in range(k):
            d = (c // pow3[i]) % 3
            if d != 2 and mask[c + (2 - d) * pow3[i]]:
                ok = False
                break
        if ok:
            maximal.append(c)
    A = lil_matrix((1 << k, len(maximal)), dtype=np.int8)
    for j, c in enumerate(maximal):
        for v in members(c, k):
            A[v, j] = 1
    A = A.tocsr()[2:]                               # points n >= 2
    res = milp(c=np.ones(len(maximal)), constraints=LinearConstraint(A, lb=1, ub=np.inf),
               integrality=np.ones(len(maximal)), bounds=Bounds(0, 1),
               options={"time_limit": time_limit})
    lp = milp(c=np.ones(len(maximal)), constraints=LinearConstraint(A, lb=1, ub=np.inf),
              bounds=Bounds(0, 1))
    chosen = [maximal[j] for j in np.flatnonzero(res.x > 0.5)] if res.x is not None else []
    prefix = sum(1 for c in chosen if _is_prefix(c, k))
    return {"k": k, "J": J, "certified_cubes": sum(1 for m in mask if m), "maximal_certified_cubes": len(maximal),
            "min_cover": int(round(res.fun)) if res.x is not None else None,
            "milp_status": res.message, "lp_lower_bound": round(float(lp.fun), 3),
            "cubes_in_optimum_that_fix_a_low_prefix": prefix}


def _is_prefix(c, k):
    seen_free = False
    for i in range(k):
        d = c % 3
        c //= 3
        if d == 2:
            seen_free = True
        elif seen_free:
            return False
    return True


def main(k_to: int = 10):
    S = D.survivors(k_to)
    rows = []
    for k in range(3, k_to + 1):
        r = min_cover(k)
        r["sieve_leaves_N_k"] = 1 + 1 + sum(S[j] for j in range(1, k))
        r["survivors_S_k"] = S[k]
        rows.append(r)
        print(r, file=sys.stderr, flush=True)
    json.dump({"what": "least number of certified cubes covering [2, 2^k)", "rows": rows}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(a) for a in sys.argv[1:2]])
