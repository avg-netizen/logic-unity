"""C-R04.  Do the orbits of sieve survivors merge?

A dag-like refutation of DESC(k, J) could beat the sieve if many survivors n < 2^k reached
the same value at the same step: one learned clause "x_i = v and n > w is impossible"
would then dispose of all of them.  This script counts, for the survivors at depth k (the
n < 2^k that have not dropped below themselves within k steps), the distinct values of
T^i(n) at steps i = k, k+5, k+10, k+20.
"""
from __future__ import annotations

import json
import math
import sys

import numpy as np


def coalescence(k, extra=(0, 5, 10, 20)):
    n = np.arange(2, 1 << k, dtype=np.int64)
    x = n.copy()
    alive = np.ones(len(n), dtype=bool)
    out = {}
    for i in range(1, k + max(extra) + 1):
        xs = x[alive]
        xs = np.where(xs & 1, (3 * xs + 1) >> 1, xs >> 1)
        x[alive] = xs
        idx = np.flatnonzero(alive)
        alive[idx[xs < n[idx]]] = False
        if i - k in extra:
            out[i - k] = (int(alive.sum()), int(len(np.unique(x[alive]))))
    return out


def main(k_to: int = 24):
    rows = []
    for k in range(8, k_to + 1, 2):
        c = coalescence(k)
        s, d = c[0]
        rows.append({"k": k, "survivors": s, "distinct_values_at_step_k": d,
                     "survivors_per_distinct_value": round(s / d, 3),
                     "log2(distinct)/k": round(math.log2(d) / k, 3),
                     "later (still not dropped, distinct values)": {"k+%d" % t: c[t] for t in (5, 10, 20)}})
    json.dump({"what": "coalescence of survivor orbits", "rows": rows}, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main(*[int(a) for a in sys.argv[1:2]])
