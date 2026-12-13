"""Check build_table against plain trajectories: every z below the bound, small bound;
then a random sample at the bound used by the search."""
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cycle4_value_search import build_table, traj  # noqa: E402

M = build_table(1 << 14)
bad = [z for z in range(1, M.size) if int(M[z]) != max(traj(z))]
print("bound 2^14: mismatches", bad[:10], "count", len(bad), "M[1] =", int(M[1]), "M[27] =", int(M[27]))
t0 = time.monotonic()
M = build_table(1 << 25)
print("bound 2^25 built in", round(time.monotonic() - t0, 1), "s")
rnd = random.Random(7)
zs = [rnd.randrange(2, M.size) for _ in range(20000)] + [M.size - 1, 2, 3, 27, 8388607]
bad = [z for z in zs if int(M[z]) != max(traj(z))]
print("bound 2^25: sample of", len(zs), "mismatches", len(bad), bad[:5])
