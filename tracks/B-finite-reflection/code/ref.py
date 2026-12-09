"""B-E1.  Refutation statements and the reflection principle for resolution, as CNFs.

REF(F, s)   "the CNF F has a resolution refutation with at most s derived clauses"
            F is a constant.  Satisfiable iff such a refutation exists.
RFN(n,m,w,s) "some CNF F with m clauses of width <= w on n variables is satisfiable AND has
            a resolution refutation with s derived clauses"  --  SAT(F,alpha) & REF(F,pi)
            with F itself given by variables.  Always unsatisfiable: it is the negation of
            the soundness (reflection) of resolution at these parameters.

Proof format encoded: derived lines 0..s-1; each has a left parent and a right parent (an
axiom of F or an earlier derived line) and a pivot variable v; the left parent contains v,
the right parent contains -v, and the line contains every other literal of both parents
(weakening is allowed, tautologies are not); the last line is empty.  Axioms are not
counted as lines.  Allowing weakening does not change the least s.

Unary (pointer-by-indicator) encoding, in the style of Atserias-Bonet / Atserias-Mueller /
Garlik; it is not literally any one of their formulas (theirs are levelled or relativized),
so the asymptotic theorems are quoted as context, not as claims about this exact encoding.
"""
from __future__ import annotations

import itertools
import re
import subprocess
import tempfile
import os


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.clauses.append(tuple(lits))

    def exactly_one(self, xs):
        self.add(*xs)
        for a, b in itertools.combinations(xs, 2):
            self.add(-a, -b)

    def dimacs(self):
        out = ["p cnf %d %d" % (self.nv, len(self.clauses))]
        out += [" ".join(map(str, c)) + " 0" for c in self.clauses]
        return "\n".join(out) + "\n"


def _proof_part(cnf, n, s, m, ax_pos, ax_neg):
    """Shared REF part.  ax_pos(mi, v) / ax_neg(mi, v) return either a bool (constant
    axioms) or a CNF variable (variable axioms) saying literal v / -v is in axiom mi."""
    P = [[cnf.new() for _ in range(n)] for _ in range(s)]
    N = [[cnf.new() for _ in range(n)] for _ in range(s)]
    X = [[cnf.new() for _ in range(n)] for _ in range(s)]
    LA = [[cnf.new() for _ in range(m)] for _ in range(s)]
    RA = [[cnf.new() for _ in range(m)] for _ in range(s)]
    LL = [[cnf.new() for _ in range(i)] for i in range(s)]
    RL = [[cnf.new() for _ in range(i)] for i in range(s)]

    def imp(premises, concl):
        """premises -> concl, where items are literals or bools."""
        lits = []
        for p in premises:
            if p is True:
                continue
            if p is False:
                return
            lits.append(-p)
        if concl is True:
            return
        if concl is not False:
            lits.append(concl)
        cnf.add(*lits)

    for i in range(s):
        cnf.exactly_one(X[i])
        cnf.exactly_one(LA[i] + LL[i])
        cnf.exactly_one(RA[i] + RL[i])
        for v in range(n):
            cnf.add(-P[i][v], -N[i][v])
        for v in range(n):
            # axiom parents
            for mi in range(m):
                ap, an = ax_pos(mi, v), ax_neg(mi, v)
                # left parent: must contain +v if v is the pivot; passes its other literals
                imp([LA[i][mi], X[i][v]], ap)
                imp([LA[i][mi], ap, -X[i][v]], P[i][v])
                imp([LA[i][mi], an], N[i][v])
                imp([LA[i][mi], an, X[i][v]], False)
                # right parent: must contain -v if v is the pivot
                imp([RA[i][mi], X[i][v]], an)
                imp([RA[i][mi], an, -X[i][v]], N[i][v])
                imp([RA[i][mi], ap], P[i][v])
                imp([RA[i][mi], ap, X[i][v]], False)
            # line parents
            for j in range(i):
                imp([LL[i][j], X[i][v]], P[j][v])
                imp([LL[i][j], P[j][v], -X[i][v]], P[i][v])
                imp([LL[i][j], N[j][v]], N[i][v])
                imp([RL[i][j], X[i][v]], N[j][v])
                imp([RL[i][j], N[j][v], -X[i][v]], N[i][v])
                imp([RL[i][j], P[j][v]], P[i][v])
    for v in range(n):
        cnf.add(-P[s - 1][v])
        cnf.add(-N[s - 1][v])
    cnf.meta = {"P": P, "N": N, "X": X, "LA": LA, "RA": RA, "LL": LL, "RL": RL}
    return P, N


def ref_formula(F, n, s):
    """REF(F, s) for a constant CNF F given as a list of clauses of nonzero ints over 1..n."""
    cnf = CNF()
    m = len(F)
    pos = [[(v + 1) in c for v in range(n)] for c in F]
    neg = [[-(v + 1) in c for v in range(n)] for c in F]
    _proof_part(cnf, n, s, m, lambda mi, v: pos[mi][v], lambda mi, v: neg[mi][v])
    return cnf


def rfn_formula(n, m, w, s):
    """SAT(F, alpha) & REF(F, pi) with F variable: m clauses, width <= w, n variables."""
    cnf = CNF()
    AP = [[cnf.new() for _ in range(n)] for _ in range(m)]
    AN = [[cnf.new() for _ in range(n)] for _ in range(m)]
    alpha = [cnf.new() for _ in range(n)]
    for mi in range(m):
        for v in range(n):
            cnf.add(-AP[mi][v], -AN[mi][v])
        # width <= w: no w+1 literals
        lits = AP[mi] + AN[mi]
        if w < n:
            for combo in itertools.combinations(lits, w + 1):
                cnf.add(*[-x for x in combo])
        # SAT: a witness literal of clause mi that alpha makes true
        WP = [cnf.new() for _ in range(n)]
        WN = [cnf.new() for _ in range(n)]
        cnf.add(*(WP + WN))
        for v in range(n):
            cnf.add(-WP[v], AP[mi][v])
            cnf.add(-WP[v], alpha[v])
            cnf.add(-WN[v], AN[mi][v])
            cnf.add(-WN[v], -alpha[v])
    _proof_part(cnf, n, s, m, lambda mi, v: AP[mi][v], lambda mi, v: AN[mi][v])
    return cnf


def cadical(cnf, timeout=120):
    """Run CaDiCaL; return dict(status, conflicts, decisions, seconds)."""
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        fh.write(cnf.dimacs())
        path = fh.name
    try:
        r = subprocess.run(["cadical", "-t", str(timeout), path], capture_output=True, text=True)
    finally:
        os.unlink(path)
    out = r.stdout
    status = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "TIMEOUT")

    def grab(name):
        mo = re.search(r"^c %s:\s+(\d+)" % name, out, re.M)
        return int(mo.group(1)) if mo else None

    mo = re.search(r"^c total process time since initialization:\s+([\d.]+)", out, re.M)
    return {
        "status": status,
        "conflicts": grab("conflicts"),
        "decisions": grab("decisions"),
        "seconds": float(mo.group(1)) if mo else None,
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
    }


# ---- small unsatisfiable families -------------------------------------------------------

def complete(k):
    """All 2^k clauses on k variables."""
    return [[(v + 1) if b else -(v + 1) for v, b in enumerate(bits)]
            for bits in itertools.product([0, 1], repeat=k)], k


def php(holes):
    """Pigeonhole: holes+1 pigeons into `holes` holes."""
    pig = holes + 1
    var = lambda i, j: i * holes + j + 1
    F = [[var(i, j) for j in range(holes)] for i in range(pig)]
    for j in range(holes):
        for a, b in itertools.combinations(range(pig), 2):
            F.append([-var(a, j), -var(b, j)])
    return F, pig * holes


def parity_cycle(k):
    """Tseitin on a k-cycle with one odd charge: x_i xor x_(i+1) = c_i, sum c_i odd."""
    F = []
    for i in range(k):
        a, b = i + 1, (i + 1) % k + 1
        if i == 0:   # a xor b = 1
            F += [[a, b], [-a, -b]]
        else:        # a xor b = 0
            F += [[a, -b], [-a, b]]
    return F, k


def chain(k):
    """x1, x1->x2, ..., x_(k-1)->x_k, -x_k : unit-refutable in k steps."""
    F = [[1]] + [[-(i), i + 1] for i in range(1, k)] + [[-k]]
    return F, k
