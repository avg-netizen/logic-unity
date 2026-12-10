"""D-R02.  Small laws on seeded tables: which leave non-flat tables at N = 4?

All equations l = r between terms in one binary operation with at most two operations on
each side and the same variables on both sides (up to renaming and swapping sides): 69
laws.  For each: is there a seeded table (a * 1 = a + 1) on Z_2; and on Z_4, how many flat
and how many non-flat seeded tables satisfy it (counted up to a cap).

This is a first look at LU-D-Q4, at one size only.  Left self-distributivity itself has
three operations on one side and is outside this range (it is in seeded_census.py).
Runs in about 2 seconds.
"""
from __future__ import annotations

import collections
import itertools
import json
import sys

import z3

VARS = "abc"


def terms(nops):
    if nops == 0:
        return list(VARS)
    return [(l, r) for k in range(nops) for l in terms(k) for r in terms(nops - 1 - k)]


def show(t):
    return t if isinstance(t, str) else "(" + show(t[0]) + "*" + show(t[1]) + ")"


def vars_of(t):
    return {t} if isinstance(t, str) else vars_of(t[0]) | vars_of(t[1])


def rename(t, m):
    return m[t] if isinstance(t, str) else (rename(t[0], m), rename(t[1], m))


def canon(l, r):
    return min((show(rename(x, dict(zip(VARS, p)))), show(rename(y, dict(zip(VARS, p)))))
               for p in itertools.permutations(VARS) for x, y in ((l, r), (r, l)))


def ev(t, env, tab):
    return env[t] if isinstance(t, str) else tab[ev(t[0], env, tab)][ev(t[1], env, tab)]


def has_model_2(l, r):
    for x, y in itertools.product(range(2), repeat=2):
        tab = [[x, 1], [y, 0]]
        if all(ev(l, dict(zip(VARS, v)), tab) == ev(r, dict(zip(VARS, v)), tab)
               for v in itertools.product(range(2), repeat=3)):
            return True
    return False


def zterm(t, env, f):
    return env[t] if isinstance(t, str) else f(zterm(t[0], env, f), zterm(t[1], env, f))


def count_models(l, r, N=4, cap=4):
    """(flat, non-flat) seeded models on Z_N, each counted up to cap, and one non-flat table."""
    f = z3.Function("f", z3.IntSort(), z3.IntSort(), z3.IntSort())
    s = z3.Solver()
    R = range(N)
    for a in R:
        s.add(f(a, 1) == (a + 1) % N)
        for b in R:
            s.add(0 <= f(a, b), f(a, b) < N)
    for v in itertools.product(R, repeat=3):
        env = dict(zip(VARS, v))
        s.add(zterm(l, env, f) == zterm(r, env, f))
    flat = z3.And([f((a + 1) % N, b) == (f(a, b) + 1) % N for a in R for b in R])

    def cnt(extra):
        s.push()
        s.add(extra)
        tabs = []
        while len(tabs) < cap and s.check() == z3.sat:
            m = s.model()
            t = [[m.eval(f(a, b), model_completion=True).as_long() for b in R] for a in R]
            tabs.append(t)
            s.add(z3.Or([f(a, b) != t[a][b] for a in R for b in R]))
        s.pop()
        return tabs
    fl, nf = cnt(flat), cnt(z3.Not(flat))
    return len(fl), len(nf), (nf[0] if nf else None)


def census(maxops=2):
    T = [t for k in range(maxops + 1) for t in terms(k)]
    laws = {}
    for l, r in itertools.combinations(T, 2):
        if vars_of(l) == vars_of(r):
            laws.setdefault(canon(l, r), (l, r))
    classes = collections.Counter()
    few = []
    for key, (l, r) in sorted(laws.items()):
        if not has_model_2(l, r):
            classes["no seeded table on Z_2"] += 1
            continue
        nf, nn, tab = count_models(l, r)
        if nf + nn == 0:
            classes["no seeded table on Z_4"] += 1
        elif nn == 0:
            classes["only flat tables on Z_4"] += 1
        elif nn < 4:
            classes["one to three non-flat tables on Z_4"] += 1
            few.append({"law": key[0] + " = " + key[1], "flat": nf, "non-flat": nn, "a non-flat table": tab})
        else:
            classes["four or more non-flat tables on Z_4"] += 1
    return {"laws": len(laws), "classes": dict(classes), "laws with one to three non-flat tables": few}


if __name__ == "__main__":
    json.dump({"what": "laws with at most two operations per side on seeded tables", "census": census()},
              sys.stdout, indent=1)
    print()
