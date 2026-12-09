"""C-E5 / bridge B<->C.  Bounded Collatz as a family of tautologies.

DESC_k :  "every n with 2 <= n < 2^k drops below itself within J_k steps of T",
where J_k is the true maximum dropping time for n < 2^k (found by brute force).  As a
statement about a k-bit input it is a tautology of size polynomial in k and J_k.

How hard is DESC_k to *prove*?  The residue sieve proves it by case analysis on low bits,
with about 2^(0.95 k) cases asymptotically (collatz.survivors).  A system that could
formalize a real invariant would prove it in size polynomial in k.  So the growth of proof
size of DESC_k in a proof system S measures how far S is from seeing an invariant.

Here: bit-blast the negation with z3 and record CDCL conflicts.  A pilot.  Conflicts are a
proxy for resolution proof size, not a bound, and z3 preprocesses the bit-vector formula.

Usage: python3 collatz_tautologies.py [kmax] [timeout_seconds_per_k]
"""
from __future__ import annotations

import json
import sys
import time

import z3


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def brute(k):
    """Max dropping time and max value reached before dropping, over 2 <= n < 2^k."""
    J, top, arg = 0, 0, 2
    for n in range(2, 1 << k):
        x, j, m = n, 0, n
        while x >= n:
            x = T(x)
            j += 1
            m = max(m, x)
        if j > J:
            J, arg = j, n
        top = max(top, m)
    return J, top, arg


def desc_unsat(k, J, top, timeout):
    W = top.bit_length() + 2
    n = z3.BitVec("n", W)
    s = z3.SolverFor("QF_BV")
    s.set("timeout", int(timeout * 1000))
    s.add(z3.UGE(n, 2), z3.ULT(n, 1 << k))
    x = n
    one = z3.BitVecVal(1, W)
    for j in range(J):
        odd = z3.Extract(0, 0, x) == 1
        x = z3.If(odd, z3.LShR(3 * x + one, 1), z3.LShR(x, 1))
        s.add(z3.UGE(x, n))       # has not dropped below n after j+1 steps
    t0 = time.time()
    r = s.check()
    dt = time.time() - t0
    st = s.statistics()
    stats = {key: st.get_key_value(key) for key in st.keys()}
    conflicts = stats.get("conflicts", stats.get("sat conflicts"))
    return str(r), conflicts, round(dt, 2), W


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    timeout = float(sys.argv[2]) if len(sys.argv) > 2 else 300
    rows = []
    for k in range(3, kmax + 1):
        J, top, arg = brute(k)
        r, conflicts, dt, W = desc_unsat(k, J, top, timeout)
        row = {"k": k, "J_k": J, "slowest_n": arg, "max_value_bits": top.bit_length(),
               "width": W, "result": r, "conflicts": conflicts, "seconds": dt}
        rows.append(row)
        print(row, file=sys.stderr, flush=True)
        if r != "unsat":
            break
    json.dump({"what": "CDCL cost of bounded Collatz descent tautologies DESC_k", "rows": rows},
              sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
