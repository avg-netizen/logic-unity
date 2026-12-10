"""D-R01.  Census of seeded tables on Z_N (a * 1 = a + 1) under neighbouring laws.

Quick sanity companion to lean/LogicUnity/TrackD/ProofsSeeded.lean; the universal
statements are proved there.  Here, for small N:

  LD        how many seeded left self-distributive tables (solver; counts up to 2);
  RD        how many seeded right self-distributive tables (solver);
  medial    all medial seeded tables, by enumerating column 0 (a permutation r with
            a * b = r^(1-b)(a) + b, notes D-R01 section 3) and testing the law;
  flat      which of these satisfy (a + 1) * b = a * b + 1.

Runs in a few seconds.
"""
from __future__ import annotations

import itertools
import json
import sys

import z3

LAWS = {
    "LD": lambda f, a, b, c: f(a, f(b, c)) == f(f(a, b), f(a, c)),
    "RD": lambda f, a, b, c: f(f(a, b), c) == f(f(a, c), f(b, c)),
}


def solver_tables(N, law, limit=3):
    """Seeded tables on Z_N satisfying a three-variable law, up to `limit` of them."""
    f = z3.Function("f", z3.IntSort(), z3.IntSort(), z3.IntSort())
    s = z3.Solver()
    R = range(N)
    for a in R:
        s.add(f(a, 1 % N) == (a + 1) % N)
        for b in R:
            s.add(0 <= f(a, b), f(a, b) < N)
    for a, b, c in itertools.product(R, repeat=3):
        s.add(LAWS[law](f, a, b, c))
    out = []
    while len(out) < limit and s.check() == z3.sat:
        m = s.model()
        t = [[m.eval(f(a, b), model_completion=True).as_long() for b in R] for a in R]
        out.append(t)
        s.add(z3.Or([f(a, b) != t[a][b] for a in R for b in R]))
    return out


def is_flat(t):
    N = len(t)
    return all(t[(a + 1) % N][b] == (t[a][b] + 1) % N for a in range(N) for b in range(N))


def is_medial(t):
    R = range(len(t))
    return all(t[t[a][b]][t[c][d]] == t[t[a][c]][t[b][d]] for a in R for b in R for c in R for d in R)


def medial_tables(N):
    """All medial seeded tables: column 0 is a permutation r and a*b = r^(1-b)(a) + b."""
    out = []
    for r in itertools.permutations(range(N)):
        pw = [list(range(N))]
        for _ in range(N):
            pw.append([r[x] for x in pw[-1]])
        if pw[N] != pw[0]:
            continue
        t = [[(pw[(1 - b) % N][a] + b) % N for b in range(N)] for a in range(N)]
        if is_medial(t):
            out.append(t)
    return out


def medial_solver_count(N, limit=40):
    """Independent count of medial seeded tables, by the solver."""
    f = z3.Function("f", z3.IntSort(), z3.IntSort(), z3.IntSort())
    s = z3.Solver()
    R = range(N)
    for a in R:
        s.add(f(a, 1 % N) == (a + 1) % N)
        for b in R:
            s.add(0 <= f(a, b), f(a, b) < N)
    for a, b, c, d in itertools.product(R, repeat=4):
        s.add(f(f(a, b), f(c, d)) == f(f(a, c), f(b, d)))
    n = 0
    while n < limit and s.check() == z3.sat:
        m = s.model()
        t = [[m.eval(f(a, b), model_completion=True).as_long() for b in R] for a in R]
        n += 1
        s.add(z3.Or([f(a, b) != t[a][b] for a in R for b in R]))
    return n


def affine(t):
    """Is t of the form a*b = a + l*(b-1) + 1 ?"""
    N = len(t)
    return any(all(t[a][b] == (a + l * (b - 1) + 1) % N for a in range(N) for b in range(N)) for l in range(N))


def census(nmax_solver=8, nmax_medial=7):
    rows = []
    for N in range(1, nmax_solver + 1):
        ld = solver_tables(N, "LD")
        rd = solver_tables(N, "RD")
        row = {"N": N, "LD tables": len(ld), "LD flat": sum(map(is_flat, ld)),
               "RD tables": len(rd), "RD table is a*b = a+1": all(
                   t[a][b] == (a + 1) % N for t in rd for a in range(N) for b in range(N))}
        if N <= nmax_medial:
            md = medial_tables(N)
            row.update({"medial tables": len(md), "medial flat": sum(map(is_flat, md)),
                        "medial affine": sum(map(affine, md)),
                        "medial with right identity": sum(all(t[a][0] == a for a in range(N)) for t in md)})
            if N <= 6:
                row["medial tables (solver)"] = medial_solver_count(N)
        rows.append(row)
    return rows


if __name__ == "__main__":
    json.dump({"what": "seeded tables on Z_N under LD, RD and the medial law", "census": census()},
              sys.stdout, indent=1)
    print()
