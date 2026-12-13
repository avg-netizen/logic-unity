"""Does the block f have a period-4 certificate with n >= 4?  (Input to the dimension-5
split argument sketched in REPORT.md; not used by any Lean statement.)

Usage: python3 e4_scan.py [seconds]
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import scan, words  # noqa: E402

budget = float(sys.argv[1]) if len(sys.argv) > 1 else 10.0
t0 = time.monotonic()
out = {"stages": []}
s3 = words(3)
r = scan("E4: u=f, sides<=3, n in 4..6, c = 4", s3, s3, ["f"], range(4, 7), 4, 1,
         t0 + budget, out, 2_000_000)
full = [s for s in r["survivors"] if s["status"] == "found" and s.get("all_rules")]
print("candidates", r["candidates"], "value hits", r["value_hits"], "complete", r["complete"],
      "found with all rules", len(full), "seconds", round(time.monotonic() - t0, 1))
for s in sorted(full, key=lambda s: len(s["shortest"]))[:5]:
    print(" ", s["from"], "->", s["to"], "n", s["n"], "c", s["c"], s["values"],
          "shortest", len(s["shortest"]), "steps")
