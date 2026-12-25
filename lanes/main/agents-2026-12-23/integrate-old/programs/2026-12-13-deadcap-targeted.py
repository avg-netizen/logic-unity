#!/usr/bin/env python3
"""
Targeted search for dead caps (and twoDom violations on live levels) in Under Floor.F,
starting from bare(1), bare(2), bare(3), bare(4) with E(m) up to m=3 and pre/M/del.
"""

from collections import deque
import importlib.util

# Load exact raw operations from our sibling script
spec = importlib.util.spec_from_file_location(
    "dc", "/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-deadcap-under-floor.py"
)
dc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dc)

def make_bare(n):
    rows = list(dc.BASE)
    for k in range(n):
        i = 3 + 2 * k
        rows.append(((0, 1, 2, i, i + 1), 2))
        rows.append(((2, i, i + 1, i + 2), 1))
    return tuple(rows)

def find_sibling_entries_and_violations(P):
    """
    Check if P has any pair of sibling entries w4(x,y,z1) and w4(x,y,z2) (z1 < z2)
    AND a later row at idx > z2 mentioning some v with y < v < z2.
    (Necessary condition for a dead cap on level(x,y,z2)!)
    """
    entries_by_xy = {}
    for idx, (e, s) in enumerate(P, 1):
        if len(e) == 4 and s == 1 and idx >= 3:
            x, y, k, _ = e
            if k == idx:
                # distinguish entry from pair: for entry, row y is w6(_,_,_,x,y)
                if 1 <= y <= len(P):
                    re, rs = P[y - 1]
                    if len(re) == 6 and rs == 3 and re[3] == x and re[4] == y:
                        entries_by_xy.setdefault((x, y), []).append(k)
    siblings = {xy: ks for xy, ks in entries_by_xy.items() if len(ks) >= 2}
    violations = []
    for (x, y), ks in siblings.items():
        for z in ks[1:]:
            # check rows after z (1-based > z) for any entry v with y < v < z
            for idx in range(z + 1, len(P) + 1):
                e, s = P[idx - 1]
                bad = [v for v in e if y < v < z]
                if bad:
                    violations.append((x, y, z, idx, bad))
    return siblings, violations

def run_targeted(start_name, start_P, max_len=30, max_nodes=60000):
    q = deque([(start_P, [start_name])])
    seen = {start_P}
    visited = 0
    dead_cap_witness = None
    sibling_witness = None
    violation_witness = None

    while q and visited < max_nodes:
        P, path = q.popleft()
        visited += 1

        if dc.is_dead_cap(P) and dead_cap_witness is None:
            dead_cap_witness = (P, path)
            break

        sibs, viols = find_sibling_entries_and_violations(P)
        if sibs and sibling_witness is None:
            sibling_witness = (P, path, sibs)
        if viols and violation_witness is None:
            violation_witness = (P, path, viols)

        kind, kids = dc.raw_case_and_children(P, max_E=3)
        transitions = []
        for idx, K in enumerate(kids):
            label = f"{kind}({idx+1})" if kind == "E" else kind
            transitions.append((K, label))
        if len(P) > 2:
            transitions.append((P[:-1], "pre"))
        for K, label in transitions:
            if len(K) <= max_len and K not in seen:
                seen.add(K)
                q.append((K, path + [label]))

    print(f"=== Start: {start_name} (visited={visited}, seen={len(seen)}) ===")
    print(f"  Dead cap found: {dead_cap_witness is not None}")
    print(f"  Sibling entries found: {sibling_witness is not None}")
    if sibling_witness:
        P, path, sibs = sibling_witness
        print(f"    First sibling entries at len={len(P)}, path={path}, sibs={sibs}")
    print(f"  Post-sibling (y < v < z) violation found: {violation_witness is not None}")
    if violation_witness:
        P, path, viols = violation_witness
        print(f"    First violation at len={len(P)}, path={path}, viols={viols}")
        for idx, (re, rs) in enumerate(P, 1):
            print(f"      {idx:2d}: {list(re)}/{rs}")
    if dead_cap_witness:
        P, path = dead_cap_witness
        print(f"  !!! DEAD CAP WITNESS (len={len(P)}, path={path}) !!!")
        for idx, (re, rs) in enumerate(P, 1):
            print(f"      {idx:2d}: {list(re)}/{rs}")

if __name__ == "__main__":
    for n in (2, 3):
        run_targeted(f"bare({n})", make_bare(n), max_len=28, max_nodes=50000)
