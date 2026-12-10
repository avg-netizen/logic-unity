"""D-R04.  Twisted and ternary left self-distributivity on seeded tables (last D-I test).

Twisted law, sigma(a) = a + s:      a * (b * c) = (a * b) * ((a + s) * c),   seed a * 1 = a + 1.
Ternary law:                        f(a, b, f(c, d, e)) = f(f(a,b,c), f(a,b,d), f(a,b,e)),
                                    seeds f(a, b, 1) = a + 1 | b + 1 | a + b + 1.

For N = 2, 4 (and 8 for the twisted law): how many tables (counted up to a cap), how many
are flat, and for the ternary law whether every map c -> f(a, b, c) is a row of the Laver
table of the same size.  The universal statements are in
lean/LogicUnity/TrackD/ProofsReductions.lean; this is the small census that goes with them.
Runs in a few seconds.
"""
from __future__ import annotations

import itertools
import json
import os
import sys

import z3

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                                "A-reflection-algebra", "code"))
import laver    # noqa: E402


def models(N, arity, constraints, cap):
    f = z3.Function("f", *([z3.IntSort()] * (arity + 1)))
    s = z3.Solver()
    s.set("timeout", 6000)
    R = range(N)
    cells = list(itertools.product(R, repeat=arity))
    for c in cells:
        s.add(0 <= f(*c), f(*c) < N)
    constraints(s, f, R)
    out = []
    while len(out) < cap:
        r = s.check()
        if r != z3.sat:
            return out, (r == z3.unsat)
        m = s.model()
        t = {c: m.eval(f(*c), model_completion=True).as_long() for c in cells}
        out.append(t)
        s.add(z3.Or([f(*c) != t[c] for c in cells]))
    return out, False


def twisted(N, shift, cap=4):
    def cons(s, f, R):
        for a in R:
            s.add(f(a, 1 % N) == (a + 1) % N)
        for a, b, c in itertools.product(R, repeat=3):
            s.add(f(a, f(b, c)) == f(f(a, b), f((a + shift) % N, c)))
    ms, complete = models(N, 2, cons, cap)
    flat = sum(all(t[((a + 1) % N, b)] == (t[(a, b)] + 1) % N for a in range(N) for b in range(N)) for t in ms)
    return {"tables (cap %d)" % cap: len(ms), "count complete": complete, "flat": flat}


def laver_rows(N):
    n = N.bit_length() - 1
    t = laver.table(n)
    return {tuple(t[a][c if c else N] % N for c in range(N)) for a in range(1, N + 1)}


SEEDS = {"f(a,b,1) = a+1": lambda a, b, N: (a + 1) % N,
         "f(a,b,1) = b+1": lambda a, b, N: (b + 1) % N,
         "f(a,b,1) = a+b+1": lambda a, b, N: (a + b + 1) % N}


def ternary(N, seed, cap=40):
    def cons(s, f, R):
        for a, b in itertools.product(R, repeat=2):
            s.add(f(a, b, 1 % N) == SEEDS[seed](a, b, N))
        for a, b, c, d, e in itertools.product(R, repeat=5):
            s.add(f(a, b, f(c, d, e)) == f(f(a, b, c), f(a, b, d), f(a, b, e)))
    ms, complete = models(N, 3, cons, cap)
    rows = laver_rows(N)
    R = range(N)
    laver_like = sum(all(tuple(t[(a, b, c)] for c in R) in rows for a in R for b in R) for t in ms)
    flat = sum(all(t[((a + 1) % N, b, c)] == (t[(a, b, c)] + 1) % N for a in R for b in R for c in R)
               for t in ms)
    return {"tables (cap %d)" % cap: len(ms), "count complete": complete,
            "every map c -> f(a,b,c) is a Laver row": laver_like,
            "flat in the first argument": flat}


if __name__ == "__main__":
    out = {"what": "twisted and ternary left self-distributivity on seeded tables",
           "twisted, sigma(a) = a + s": {"N=%d, s=%d" % (N, s): twisted(N, s)
                                        for N in (2, 4, 8) for s in range(N)},
           "ternary": {"N=%d, %s" % (N, seed): ternary(N, seed) for N in (2, 4) for seed in SEEDS}}
    json.dump(out, sys.stdout, indent=1)
    print()
