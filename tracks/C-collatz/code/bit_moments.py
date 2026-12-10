"""C-R17.  Moment-balanced certificates of every degree (the engine of C-R16, general).

A certificate of degree D and length k is a family of derivations between binary words
◁w▷ with |w| = k (w the binary expansion of a number in [2^k, 2^(k+1)) after its leading
1; 0 -> f, 1 -> t), with positive integer weights, such that for every set S of at most D
bit positions the weighted number of sources with ones on S equals that of targets, and
at least one derivation uses all eleven rules.  Lean
(`lean/LogicUnity/TrackC/ProofsBitMoments.lean`): if the value of binary words of length
k is a polynomial of degree <= D in the bits, a certificate of degree D and length k
excludes a strict rule.

Edges: pairs (a, b) of numbers of the same bit length with b on the T-orbit of a.  The
derivation is found by the deterministic strategy of `lanes/astra/C-triangular/
binary_paths.derive`.  A linear program (cost: path length) nominates a support with an
all-rule edge; exact integer weights are recovered from the nullspace of the support.

    python3 bit_moments.py D k [max edges per source]   # writes ../results/bit_moments_D{D}_k{k}.json
"""
import json
import os
import sys
from functools import reduce
from itertools import combinations
from math import gcd

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "lanes", "astra", "C-triangular"))
from binary_paths import NAMES, bits, derive  # noqa: E402


def orbit_same_length(a, k, limit):
    out, n = [], a
    while n != 1 and len(out) < limit:
        n = n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
        if (1 << k) <= n < (2 << k):
            out.append(n)
    return out


def word(n):
    return "<" + bits(n) + ">"


def masks(k, D):
    return [sum(1 << i for i in ids) for t in range(1, D + 1) for ids in combinations(range(k), t)]


def candidates(k, per_source):
    edges = []
    for a in range(1 << k, 2 << k):
        for b in orbit_same_length(a, k, per_source):
            path = derive(word(a), word(b))
            edges.append((a, b, path, set(r for r, _ in path) == set(NAMES)))
    return edges


def nominate(k, D, per_source=2):
    E = candidates(k, per_source)
    M = masks(k, D)
    rows, cols, data = [], [], []
    for j, (a, b, _, _) in enumerate(E):
        for i, m in enumerate(M):
            v = int(a & m == m) - int(b & m == m)
            if v:
                rows.append(i); cols.append(j); data.append(float(v))
        if E[j][3]:
            rows.append(len(M)); cols.append(j); data.append(1.0)
    A = coo_matrix((data, (rows, cols)), shape=(len(M) + 1, len(E))).tocsr()
    rhs = np.zeros(len(M) + 1); rhs[-1] = 1
    cost = [len(e[2]) for e in E]
    res = linprog(cost, A_eq=A, b_eq=rhs, bounds=(0, None), method="highs")
    if res.status != 0:
        return None, len(E), len(M)
    return [E[j] for j in range(len(E)) if res.x[j] > 1e-9], len(E), len(M)


def exact_weights(support, k, D):
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix
    M = masks(k, D)
    mat = [[int(a & m == m) - int(b & m == m) for a, b, _, _ in support] for m in M]
    basis = DomainMatrix.from_list(mat, ZZ).nullspace().to_list()
    if len(basis) != 1:
        return None
    w = [int(x) for x in basis[0]]
    g = reduce(gcd, w)
    if w[0] < 0:
        g = -g
    w = [x // g for x in w]
    return w if all(x > 0 for x in w) else None


def verify(cert, k, D):
    assert all((1 << k) <= a < (2 << k) and (1 << k) <= b < (2 << k) and w > 0 for a, b, w in cert)
    for m in [0] + masks(k, D):
        assert sum(w * ((a & m == m) - (b & m == m)) for a, b, w in cert) == 0
    for a, b, _ in cert:
        assert b in orbit_same_length(a, k, 10 ** 6)
    return True


def build(D, k, per_source=2):
    support, ncand, nmask = nominate(k, D, per_source)
    if support is None:
        return {"degree": D, "length": k, "candidates": ncand, "monomials": nmask, "found": False}
    w = exact_weights(support, k, D)
    if w is None:
        return {"degree": D, "length": k, "candidates": ncand, "monomials": nmask, "found": False,
                "note": "support without a unique positive integer weighting"}
    cert = [[a, b, x] for (a, b, _, _), x in zip(support, w)]
    verify(cert, k, D)
    paths = [p for _, _, p, _ in support]
    allrule = [i for i, (_, _, _, ok) in enumerate(support) if ok]
    return {"degree": D, "length": k, "candidates": ncand, "monomials": nmask, "found": True,
            "edges": len(cert), "rewrite steps": sum(map(len, paths)), "all-rule edges": len(allrule),
            "max weight digits": len(str(max(x for *_, x in cert))), "certificate": cert,
            "first all-rule edge": allrule[0]}


if __name__ == "__main__":
    D, k = int(sys.argv[1]), int(sys.argv[2])
    per = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    res = build(D, k, per)
    print({x: y for x, y in res.items() if x != "certificate"})
    if res.get("found"):
        with open(os.path.join(HERE, "..", "results", f"bit_moments_D{D}_k{k}.json"), "w") as fh:
            json.dump(res, fh, indent=1)
