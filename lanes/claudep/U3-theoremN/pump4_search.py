"""U3-theoremN step 3: search for a pumping certificate  <p u^n q>  ->+  <p u^(n+c) q>.

Reuses RULES / value from tracks/C-collatz/code/rewriting.py (the module behind
orbit_certificates.py, which produced 31 -> 283 and 145 -> 577).

Two stages per candidate (p, u, q, n, c):

 1. VALUE FILTER (exact, no cap).  Every auxiliary rule preserves the value of a string
    and each dynamic rule applies the Collatz map T, so  <s> ->* <e>  forces value(e) to
    lie on the T-trajectory of value(s).  A candidate whose target value is not on the
    trajectory has no derivation at all.
 2. REPLAY SEARCH (only for survivors).  Breadth-first search from <s>, pruned to strings
    whose value lies on the trajectory segment between the two values.  The set of such
    strings is finite, so an uncapped run is exact; a capped run is reported as undecided.

Modes:
  validate          dimension-3 shape (n >= 2, 2 | c) on a small family: must rediscover
                    <t1^2> -> <t1^4> and <tf^4 1> -> <tf^6 1>.
  dim4 [seconds]    dimension-4 shape (n >= 3, 6 | c), wall-clock budget (default 600).
"""
from __future__ import annotations

import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tracks", "C-collatz", "code"))
from rewriting import RULES, value  # noqa: E402

DYNAMIC = {0, 1}
ALPHABET = "ft012"
AFF = {"f": (2, 0), "t": (2, 1), "0": (3, 0), "1": (3, 1), "2": (3, 2)}
RULE_NAMES = ["fR", "tR", "f0", "f1", "f2", "t0", "t1", "t2", "l0", "l1", "l2"]


def affine(w):
    """The map x -> a*x + b computed by reading w left to right."""
    a, b = 1, 0
    for ch in w:
        m, k = AFF[ch]
        a, b = m * a, m * b + k
    return a, b


def words(maxlen):
    out = [""]
    for k in range(1, maxlen + 1):
        out += ["".join(t) for t in itertools.product(ALPHABET, repeat=k)]
    return out


def primitive(x):
    return not any(len(x) % k == 0 and x == x[:k] * (len(x) // k) for k in range(1, len(x)))


def blocks(length):
    return [x for x in ("".join(t) for t in itertools.product(ALPHABET, repeat=length)) if primitive(x)]


def succ_pos(w):
    """(rule index, position, result) for every one-step rewrite of w."""
    for i, (l, r) in enumerate(RULES):
        k = w.find(l)
        while k >= 0:
            yield i, k, w[:k] + r + w[k + len(l):]
            k = w.find(l, k + 1)


def replay(path, s):
    """Independent replay with the semantics of Lean's applyAt."""
    w = s
    for i, k in path:
        l, r = RULES[i]
        assert w[k:k + len(l)] == l, (w, i, k)
        w = w[:k] + r + w[k + len(l):]
    return w


def confirm(s, e, deadline, cap):
    """Pruned BFS.  Returns dict with status found / absent / undecided."""
    vs, ve = value(s), value(e)
    allowed = {vs}
    x = vs
    while x != ve:
        x = x >> 1 if not x & 1 else (3 * x + 1) >> 1
        allowed.add(x)
    val = {s: vs}
    parent = {s: None}
    frontier = [s]
    while frontier:
        nxt = []
        for w in frontier:
            vw = val[w]
            for i, k, v in succ_pos(w):
                if v in parent:
                    continue
                if i in DYNAMIC:
                    if vw == ve:
                        continue
                    vv = vw >> 1 if not vw & 1 else (3 * vw + 1) >> 1
                else:
                    vv = vw
                if vv not in allowed:
                    continue
                val[v] = vv
                parent[v] = (w, i, k)
                nxt.append(v)
            if len(parent) > cap or time.monotonic() > deadline:
                return {"status": "undecided", "states": len(parent)}
        frontier = nxt
    if e not in parent:
        return {"status": "absent", "states": len(parent)}
    # strings from which e is reachable, with one forward step each
    pred = {}
    for w in parent:
        for i, k, v in succ_pos(w):
            if v in parent:
                pred.setdefault(v, []).append((w, i, k))
    forward = {e: None}
    stack = [e]
    while stack:
        v = stack.pop()
        for w, i, k in pred.get(v, ()):
            if w not in forward:
                forward[w] = (v, i, k)
                stack.append(w)

    def to(w):
        p = []
        while parent[w] is not None:
            w0, i, k = parent[w]
            p.append((i, k))
            w = w0
        return p[::-1]

    def onward(w):
        p = []
        while forward[w] is not None:
            v, i, k = forward[w]
            p.append((i, k))
            w = v
        return p

    per_rule = {}
    for w in forward:
        for i, k, v in succ_pos(w):
            if v in forward and i not in per_rule:
                path = to(w) + [(i, k)] + onward(v)
                assert replay(path, s) == e
                per_rule[i] = path
    shortest = to(e)
    assert replay(shortest, s) == e
    return {"status": "found", "states": len(parent), "back": len(forward),
            "rules_used": sorted(per_rule), "all_rules": len(per_rule) == len(RULES),
            "shortest": shortest, "per_rule": {RULE_NAMES[i]: p for i, p in per_rule.items()}}


def scan(stage, sides_p, sides_q, xs, ns, cstep, kmax, deadline, out, bfs_cap, skip=None):
    """Value filter over the family; survivors go to confirm().  Deterministic order."""
    rec = {"stage": stage, "blocks": len(xs), "n": list(ns), "c": [cstep * k for k in range(1, kmax + 1)],
           "candidates": 0, "value_hits": 0, "complete": False, "survivors": []}
    out["stages"].append(rec)
    qmaps = [(q, affine(q)) for q in sides_q]
    nmax = max(ns)
    t0 = time.monotonic()
    for x in xs:
        ax, bx = affine(x)
        for p in sides_p:
            if p.endswith(x):
                continue
            if time.monotonic() > deadline:
                rec["stopped_at"] = {"x": x, "p": p}
                rec["seconds"] = round(time.monotonic() - t0, 1)
                return rec
            a, b = affine(p)
            y = [a + b]
            for _ in range(nmax + cstep * kmax):
                y.append(ax * y[-1] + bx)
            for q, (aq, bq) in qmaps:
                if q.startswith(x):
                    continue
                if skip is not None and skip(p, q):
                    continue
                for n in ns:
                    rec["candidates"] += 1
                    v = aq * y[n] + bq
                    targets = {aq * y[n + cstep * k] + bq: k for k in range(1, kmax + 1)}
                    tmin = min(targets)
                    z = v
                    steps = 0
                    while z != 1:
                        z = z >> 1 if not z & 1 else (3 * z + 1) >> 1
                        steps += 1
                        if z >= tmin and z in targets:
                            k = targets[z]
                            rec["value_hits"] += 1
                            s = "<" + p + x * n + q + ">"
                            e = "<" + p + x * (n + cstep * k) + q + ">"
                            assert value(s) == v and value(e) == z
                            res = confirm(s, e, min(deadline, time.monotonic() + 120), bfs_cap)
                            res.update({"p": p, "u": x, "q": q, "n": n, "c": cstep * k,
                                        "from": s, "to": e, "values": [v, z], "T_steps": steps})
                            rec["survivors"].append(res)
                            print("  value hit", s, "->", e, v, z, res["status"],
                                  "all rules" if res.get("all_rules") else "", flush=True)
                        if steps > 100000:
                            rec.setdefault("trajectory_cap_hit", []).append(v)
                            break
    rec["complete"] = True
    rec["seconds"] = round(time.monotonic() - t0, 1)
    return rec


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "validate"
    out = {"mode": mode, "stages": []}
    start = time.monotonic()
    if mode == "validate":
        deadline = start + 300
        s2 = words(2)
        scan("validate: |u|=1, sides<=2, n in 2..4, c in {2,4}", s2, s2, blocks(1), range(2, 5), 2, 2,
             deadline, out, 2_000_000)
        scan("validate: |u|=2, sides<=1, n=1, c in {1,2} (dimension-2 shape)", words(1), words(1),
             blocks(2), range(1, 2), 1, 2, deadline, out, 2_000_000)
        name = "search_validate.json"
    elif mode == "ext":
        # second pass on the remainder of the ten-minute budget (first pass used 59.2 s)
        budget = float(sys.argv[2]) if len(sys.argv) > 2 else 540.0
        deadline = start + budget
        out["budget_seconds"] = budget
        s2, s3, s4, s5 = words(2), words(3), words(4), words(5)
        cap = 3_000_000
        stages = [
            ("E: |u|=1, sides<=2, n in 3..40, c in {6,..,36}", s2, s2, blocks(1), range(3, 41), 6, None),
            ("G: |u|=1, sides<=3, n in 9..20, c in {6,12,18}", s3, s3, blocks(1), range(9, 21), 3, None),
            ("F: |u|=2, sides<=2, n in 3..14, c in {6,..,36}", s2, s2, blocks(2), range(3, 15), 6, None),
            ("I: |u|=2, sides<=4 with a side of length 4, n in 3..4, c in {6,12,18}", s4, s4, blocks(2),
             range(3, 5), 3, lambda p, q: len(p) < 4 and len(q) < 4),
            ("H: |u|=1, sides<=5 with a side of length 5, n in 3..4, c in {6,12,18}", s5, s5, blocks(1),
             range(3, 5), 3, lambda p, q: len(p) < 5 and len(q) < 5),
        ]
        for name_, sp, sq, xs, ns, kmax, skip in stages:
            if time.monotonic() > deadline:
                out["stages"].append({"stage": name_, "complete": False, "not_started": True})
                continue
            r = scan(name_, sp, sq, xs, ns, 6, kmax, deadline, out, cap, skip)
            print(name_, "candidates", r["candidates"], "value hits", r["value_hits"],
                  "complete", r["complete"], "seconds", r.get("seconds"), flush=True)
        name = "search_dim4_ext.json"
    else:
        budget = float(sys.argv[2]) if len(sys.argv) > 2 else 600.0
        deadline = start + budget
        out["budget_seconds"] = budget
        s2, s3, s4 = words(2), words(3), words(4)
        cap = 3_000_000
        stages = [
            ("A: |u|=1, sides<=3, n in 3..8, c in {6,12,18}", s3, s3, blocks(1), range(3, 9), None),
            ("B: |u|=2, sides<=3, n in 3..6, c in {6,12,18}", s3, s3, blocks(2), range(3, 7), None),
            ("D: |u|=3, sides<=2, n in 3..5, c in {6,12,18}", s2, s2, blocks(3), range(3, 6), None),
            ("C: |u|=1, sides<=4 with a side of length 4, n in 3..5, c in {6,12,18}", s4, s4, blocks(1),
             range(3, 6), lambda p, q: len(p) < 4 and len(q) < 4),
        ]
        for name_, sp, sq, xs, ns, skip in stages:
            if time.monotonic() > deadline:
                out["stages"].append({"stage": name_, "complete": False, "not_started": True})
                continue
            r = scan(name_, sp, sq, xs, ns, 6, 3, deadline, out, cap, skip)
            print(name_, "candidates", r["candidates"], "value hits", r["value_hits"],
                  "complete", r["complete"], "seconds", r.get("seconds"), flush=True)
        name = "search_dim4.json"
    out["seconds_total"] = round(time.monotonic() - start, 1)
    out["certificates"] = [s for st in out["stages"] for s in st.get("survivors", [])
                           if s["status"] == "found" and s["all_rules"]]
    with open(os.path.join(HERE, name), "w") as fh:
        json.dump(out, fh, indent=1)
    for st in out["stages"]:
        print({k: v for k, v in st.items() if k != "survivors"})
    print("certificates:", [(c["from"], c["to"]) for c in out["certificates"]])
    print("total seconds", out["seconds_total"])


if __name__ == "__main__":
    main()
