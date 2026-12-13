"""Side search for the 'split period' route to dimension 4 (see REPORT.md, section 4).

Paper argument: for one block word u, a certificate  p u^n q ->+ p u^(n+c) q  with c EVEN
and n >= 3, together with a certificate  p' u^n' q' ->+ p' u^(n'+c') q'  with 3 | c'
(any n' >= 0), both applying all eleven rules, gives Theorem N in dimension 4.

This script looks for both kinds with pump4_search.scan (value filter + replay BFS):
  kind E:  c in {2, 4},  n in 3..6
  kind T:  c in {3, 9},  n in 0..6
for single-letter and two-letter blocks, sides of length <= 3 (single) / <= 2 (two-letter).

Usage: python3 split_certs.py [seconds]
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "U3-theoremN"))
from pump4_search import scan, words, blocks, replay, RULE_NAMES  # noqa: E402


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 120.0
    start = time.monotonic()
    deadline = start + budget
    out = {"stages": []}
    s3, s2 = words(3), words(2)
    cap = 2_000_000
    plan = [
        ("E1: |u|=1, sides<=3, n in 3..6, c in {2,4}", s3, s3, blocks(1), range(3, 7), 2, 2),
        ("T1: |u|=1, sides<=3, n in 0..6, c = 3", s3, s3, blocks(1), range(0, 7), 3, 1),
        ("T1': |u|=1, sides<=3, n in 0..6, c = 9", s3, s3, blocks(1), range(0, 7), 9, 1),
        ("E2: |u|=2, sides<=2, n in 3..5, c in {2,4}", s2, s2, blocks(2), range(3, 6), 2, 2),
        ("T2: |u|=2, sides<=2, n in 0..5, c = 3", s2, s2, blocks(2), range(0, 6), 3, 1),
    ]
    for name, sp, sq, xs, ns, cstep, kmax in plan:
        if time.monotonic() > deadline:
            out["stages"].append({"stage": name, "not_started": True})
            continue
        r = scan(name, sp, sq, xs, ns, cstep, kmax, deadline, out, cap)
        print(name, "candidates", r["candidates"], "value hits", r["value_hits"],
              "complete", r["complete"], "seconds", r.get("seconds"), flush=True)
    summary = {"seconds_total": round(time.monotonic() - start, 1), "stages": [], "by_block": {}}
    best = {}
    for st in out["stages"]:
        surv = st.get("survivors", [])
        full = [s for s in surv if s["status"] == "found" and s.get("all_rules")]
        summary["stages"].append({k: v for k, v in st.items() if k != "survivors"}
                                 | {"found": sum(s["status"] == "found" for s in surv),
                                    "found_all_rules": len(full),
                                    "undecided": sum(s["status"] == "undecided" for s in surv)})
        kind = st["stage"][0]
        for s in full:
            rec = summary["by_block"].setdefault(s["u"], {"E": [], "T": []})
            rec[kind].append([s["from"], s["to"], s["n"], s["c"], s["values"], len(s["shortest"])])
            key = (s["u"], kind)
            if key not in best or len(s["shortest"]) < len(best[key]["shortest"]):
                best[key] = s
    both = sorted(u for u, rec in summary["by_block"].items() if rec["E"] and rec["T"])
    summary["blocks_with_both_kinds"] = both
    for rec in summary["by_block"].values():
        for k in ("E", "T"):
            rec[k + "_count"] = len(rec[k])
            rec[k] = sorted(rec[k], key=lambda t: t[5])[:6]
    certs = {}
    for u in both:
        for kind in ("E", "T"):
            s = best[u, kind]
            for name, path in s["per_rule"].items():
                assert replay([tuple(x) for x in path], s["from"]) == s["to"]
            certs[u + ":" + kind] = {k: s[k] for k in ("p", "u", "q", "n", "c", "from", "to", "values",
                                                      "shortest", "per_rule")}
    print("blocks with both kinds:", both)
    for u in both:
        for kind in ("E", "T"):
            s = best[u, kind]
            print(" ", u, kind, s["from"], "->", s["to"], "n", s["n"], "c", s["c"], s["values"],
                  "shortest path", len(s["shortest"]), "steps")
    blob = json.dumps(summary, indent=1)
    assert len(blob) < 1_000_000
    with open(os.path.join(HERE, "split_certs_summary.json"), "w") as fh:
        fh.write(blob)
    blob = json.dumps(certs)
    if len(blob) < 1_000_000:
        with open(os.path.join(HERE, "split_certs_paths.json"), "w") as fh:
            fh.write(blob)
    else:
        print("paths not stored: too large", len(blob))
    print("total seconds", summary["seconds_total"])


if __name__ == "__main__":
    main()
