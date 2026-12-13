"""Does the block f have a certificate of period 4 or 8 with small n?  (Input to the
dimension-5 split argument sketched in REPORT.md; not used by any Lean statement.)

Usage: python3 e4b_scan.py [seconds]
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import scan, words  # noqa: E402

budget = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
t0 = time.monotonic()
out = {"stages": []}
s3 = words(3)
for name, ns, cstep in (("c = 4, n in 0..3", range(0, 4), 4), ("c = 8, n in 0..6", range(0, 7), 8)):
    r = scan("u=f, sides<=3, " + name, s3, s3, ["f"], ns, cstep, 1, t0 + budget, out, 2_000_000)
    full = [s for s in r["survivors"] if s["status"] == "found" and s.get("all_rules")]
    print("SUMMARY", name, "candidates", r["candidates"], "hits", r["value_hits"], "complete",
          r["complete"], "found with all rules", len(full), "by n",
          sorted({s["n"] for s in full}), "elapsed", round(time.monotonic() - t0, 1))
    for s in sorted(full, key=lambda s: len(s["shortest"]))[:4]:
        print("CERT", s["from"], "->", s["to"], "n", s["n"], "c", s["c"], s["values"],
              "shortest", len(s["shortest"]), "steps")
