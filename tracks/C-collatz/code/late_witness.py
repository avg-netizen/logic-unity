"""C-R04.  The price of a late witness.

LATE(k): the CNF of desc_cnf.py with all assertions removed except the last one, at a step
J by which every 3 <= n < 2^k has reached the cycle {1, 2}.  It says: some n in [3, 2^k)
has T^J(n) >= n.  It is unsatisfiable, and refuting it is closing the single certified
cube "everything" with the witness step J (C-R04, section 3).  Its cost is compared with
the cost of the full formula, where the sieve is available.
"""
from __future__ import annotations

import json
import sys

import desc_cnf as D


def total_stopping(k):
    """(max number of steps to reach 1, max value on the way) over 3 <= n < 2^k."""
    J = top = 0
    for n in range(3, 1 << k):
        x, j = n, 0
        while x != 1:
            x = D.T(x)
            j += 1
            if x > top:
                top = x
        J = max(J, j)
    return J, max(top, (1 << k) - 1)


def late_cnf(k, J, W):
    """As desc_cnf, but n >= 3 and only the assertion T^J(n) >= n."""
    F = D.CNF()
    false = F.new()
    F.add(-false)
    n = [F.new() if i < k else false for i in range(W)]
    F.add(*n[2:k], F.and2(n[0], n[1]))               # n >= 3: a bit above bit 1, or n = 3
    x = n
    for _ in range(J):
        p = x[0]
        a = x[1:] + [false]
        b = [F.and2(xi, p) for xi in x]
        c = p
        y = []
        for i in range(W):
            y.append(F.xor3(a[i], b[i], c))
            c = F.maj(a[i], b[i], c)
        x = y
    ge = None
    for i in range(W):
        xi, ni = x[i], n[i]
        g = F.new()
        if ge is None:
            F.add(-g, xi, -ni); F.add(g, -xi); F.add(g, ni)
        else:
            F.add(-g, xi, -ni); F.add(-g, xi, ge); F.add(-g, -ni, ge)
            F.add(g, -xi, ni); F.add(g, xi, ni, -ge); F.add(g, -xi, -ni, -ge)
        ge = g
    F.add(ge)
    return F


def main(k_to: int = 16, timeout: int = 600):
    S = D.survivors(k_to)
    rows = []
    for k in range(4, k_to + 1):
        J, top = total_stopping(k)
        W = top.bit_length() + 1
        late = D.run(late_cnf(k, J, W), timeout, check=(k <= 8))
        Jd, topd = D.brute(k)
        full = D.run(D.desc_cnf(k, Jd, topd.bit_length() + 1), timeout, check=False)
        rows.append({"k": k, "J_late": J, "W": W, "survivors": S[k],
                     "late": {x: late[x] for x in ("status", "clauses", "conflicts", "seconds", "drat_trim_verified")},
                     "full_conflicts": full["conflicts"],
                     "late_over_full": round(late["conflicts"] / full["conflicts"], 1) if late["conflicts"] and full["conflicts"] else None,
                     "late_conflicts_over_2^k": round(late["conflicts"] / 2 ** k, 3) if late["conflicts"] else None})
        print(rows[-1], file=sys.stderr, flush=True)
        if late["status"] != "UNSAT":
            break
    json.dump({"what": "cost of refuting with a single late assertion", "rows": rows}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(a) for a in sys.argv[1:3]])
