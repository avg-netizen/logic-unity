"""C-R03 / bridge B2.  The bounded Collatz tautologies DESC(k, J) as plain CNFs, with proof
logging.

DESC(k, J):  every n with 2 <= n < 2^k has T^i(n) < n for some 1 <= i <= J.
The CNF below is its negation: bits of n, J copies of a step circuit, and for every i the
constraint T^i(n) >= n.  It is unsatisfiable iff DESC(k, J) holds.

Step circuit.  With p the low bit of x,   T(x) = (x >> 1) + (p ? x + 1 : 0),
because (3x + 1)/2 = x + (x - 1)/2 + 1 for odd x.  So one ripple-carry adder per step:
addends (x >> 1) and (x AND p), carry-in p.  The width is chosen so that no orbit of an
n < 2^k can overflow within J steps (k + ceil(J log2(3/2)) + 1 bits), or -- for the exact
horizon -- from the true maximum reached before dropping.

Comparison x >= n by a most-significant-bit-first chain.

`run` solves with CaDiCaL writing a DRAT proof, counts its lemmas, and optionally checks it
with drat-trim.  Conflicts and lemma counts are sizes of one resolution-style refutation
found by one solver: upper bounds on what a proof needs, not lower bounds.
"""
from __future__ import annotations

import json
import math
import os
import re
import subprocess
import sys
import tempfile


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def brute(k):
    """(max dropping time, max value reached before dropping) over 2 <= n < 2^k."""
    J, top = 0, 0
    for n in range(2, 1 << k):
        x, j, m = n, 0, n
        while x >= n:
            x = T(x)
            j += 1
            if x > m:
                m = x
        if j > J:
            J = j
        if m > top:
            top = m
    return J, top


class CNF:
    def __init__(self):
        self.nv = 0
        self.cl = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        self.cl.append(lits)

    def xor3(self, a, b, c):
        o = self.new()
        for sa in (1, -1):
            for sb in (1, -1):
                for sc in (1, -1):
                    val = (sa > 0) ^ (sb > 0) ^ (sc > 0)
                    self.add(-sa * a, -sb * b, -sc * c, o if val else -o)
        return o

    def maj(self, a, b, c):
        o = self.new()
        self.add(-a, -b, o); self.add(-a, -c, o); self.add(-b, -c, o)
        self.add(a, b, -o); self.add(a, c, -o); self.add(b, c, -o)
        return o

    def and2(self, a, b):
        o = self.new()
        self.add(-a, -b, o); self.add(a, -o); self.add(b, -o)
        return o

    def dimacs(self):
        return "p cnf %d %d\n" % (self.nv, len(self.cl)) + "".join(" ".join(map(str, c)) + " 0\n" for c in self.cl)


def desc_cnf(k: int, J: int, W: int) -> CNF:
    F = CNF()
    false = F.new()
    F.add(-false)
    n = [F.new() if i < k else false for i in range(W)]
    F.add(*n[1:k])                                   # n >= 2
    x = n
    for _ in range(J):
        p = x[0]
        a = x[1:] + [false]                           # x >> 1
        b = [F.and2(xi, p) for xi in x]               # x AND p
        c = p
        y = []
        for i in range(W):
            y.append(F.xor3(a[i], b[i], c))
            c = F.maj(a[i], b[i], c)
        x = y
        # x >= n : scanning from the most significant bit; ge = "x >= n on bits >= i"
        ge = None
        for i in range(W):                            # least significant first
            xi, ni = x[i], n[i]
            g = F.new()
            if ge is None:
                # g <-> (xi or not ni)
                F.add(-g, xi, -ni); F.add(g, -xi); F.add(g, ni)
            else:
                # g <-> (xi > ni) or (xi == ni and ge)
                F.add(-g, xi, -ni)                    # not (xi=0, ni=1)
                F.add(-g, xi, ge)                     # xi=0, ni=0 -> ge
                F.add(-g, -ni, ge)                    # xi=1, ni=1 -> ge
                F.add(g, -xi, ni)                     # xi=1, ni=0 -> g
                F.add(g, xi, ni, -ge)                 # equal 0, ge -> g
                F.add(g, -xi, -ni, -ge)               # equal 1, ge -> g
            ge = g
        F.add(ge)
    return F


def survivors(kmax):
    out = {}
    cur = {0: 1}
    for j in range(1, kmax + 1):
        nxt = {}
        for a, c in cur.items():
            for a2 in (a, a + 1):
                if 3 ** a2 > 2 ** j:
                    nxt[a2] = nxt.get(a2, 0) + c
        cur = nxt
        out[j] = sum(cur.values())
    return out


def run(F: CNF, timeout: int, check: bool):
    d = tempfile.mkdtemp(prefix="desc_")
    cnf, prf = os.path.join(d, "f.cnf"), os.path.join(d, "p.drat")
    with open(cnf, "w") as fh:
        fh.write(F.dimacs())
    r = subprocess.run(["cadical", "--no-binary", "-t", str(timeout), cnf, prf], capture_output=True, text=True)
    status = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "TIMEOUT")
    g = lambda name: (lambda mo: int(mo.group(1)) if mo else None)(re.search(r"^c %s:\s+(\d+)" % name, r.stdout, re.M))
    lemmas = deletions = 0
    if os.path.exists(prf):
        with open(prf) as fh:
            for line in fh:
                if line.startswith("d"):
                    deletions += 1
                else:
                    lemmas += 1
    verified = None
    if check and status == "UNSAT":
        c = subprocess.run(["drat-trim", cnf, prf, "-t", "600"], capture_output=True, text=True)
        verified = "s VERIFIED" in c.stdout
    for f in (cnf, prf):
        if os.path.exists(f):
            os.unlink(f)
    os.rmdir(d)
    mo = re.search(r"^c total process time since initialization:\s+([\d.]+)", r.stdout, re.M)
    return {"status": status, "vars": F.nv, "clauses": len(F.cl), "conflicts": g("conflicts"),
            "proof_lemmas": lemmas, "seconds": float(mo.group(1)) if mo else None, "drat_trim_verified": verified}


def safe_width(k, J):
    return k + math.ceil(J * math.log2(1.5)) + 1


def main(kmax_exact: int = 18, kmax_relaxed: int = 12, timeout: int = 600):
    S = survivors(max(kmax_exact, kmax_relaxed))
    rows = []
    for k in range(4, kmax_exact + 1):
        J, top = brute(k)
        W = top.bit_length() + 1
        r = run(desc_cnf(k, J, W), timeout, check=(k <= 12))
        rows.append({"k": k, "horizon": "exact", "J": J, "W": W, "survivors": S[k], **r})
        print(rows[-1], file=sys.stderr, flush=True)
        if r["status"] != "UNSAT":
            break
    for k in range(4, kmax_relaxed + 1):
        Jx, _ = brute(k)
        for mult in (10, 20):
            J = mult * k
            if J < Jx:
                rows.append({"k": k, "horizon": "%dk" % mult, "J": J, "note": "horizon below the true maximum %d: satisfiable" % Jx})
                continue
            W = safe_width(k, J)
            r = run(desc_cnf(k, J, W), timeout, check=(k <= 8))
            rows.append({"k": k, "horizon": "%dk" % mult, "J": J, "W": W, "survivors": S[k], **r})
            print(rows[-1], file=sys.stderr, flush=True)
    json.dump({"what": "DESC(k, J) as plain CNF: CaDiCaL conflicts and DRAT lemma counts", "rows": rows}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(x) for x in sys.argv[1:4]])
