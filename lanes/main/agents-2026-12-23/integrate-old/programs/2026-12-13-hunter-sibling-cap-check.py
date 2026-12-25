#!/usr/bin/env python3
"""
Check whether a cap w7(x, y, z, i) in Under Floor.F EVER copies a sibling entry
w4(x, y, z') (with z < z' < i) inside its copied span [z, i).
"""
from collections import deque
import importlib.util

spec = importlib.util.spec_from_file_location(
    "dc", "/srv/vault/_Inbox/gemini/logic-unity/processed/2026-12-13-deadcap-under-floor.py"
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

def cap_copies_sibling_entry(P):
    e, s = P[-1]
    if not (len(e) == 7 and s == 3):
        return None
    x, y, z, i = e[0], e[1], e[2], e[3]
    # Check span [z, i) (1-based: indices z-1 .. i-2) for a sibling w4(x, y, z') with z < z' < i
    for idx in range(z + 1, i):
        re, rs = P[idx - 1]
        if len(re) == 4 and rs == 1 and re[0] == x and re[1] == y and re[2] == idx:
            return (x, y, z, i, idx)
    return None

def search(name, start, max_len=28, max_nodes=60000):
    q = deque([(start, [name])])
    seen = {start}
    visited = 0
    caps = 0
    witness = None
    while q and visited < max_nodes:
        P, path = q.popleft()
        visited += 1
        e, s = P[-1]
        if len(e) == 7 and s == 3:
            caps += 1
            hit = cap_copies_sibling_entry(P)
            if hit is not None:
                witness = (P, path, hit)
                break
        kind, kids = dc.raw_case_and_children(P, max_E=3)
        trans = [(K, f"{kind}({idx+1})" if kind == "E" else kind) for idx, K in enumerate(kids)]
        if len(P) > 2:
            trans.append((P[:-1], "pre"))
        for K, label in trans:
            if len(K) <= max_len and K not in seen:
                seen.add(K)
                q.append((K, path + [label]))
    print(f"=== {name}: visited={visited}, caps_seen={caps}, sibling_in_cap={witness is not None} ===")
    if witness:
        P, path, hit = witness
        print(f"  WITNESS hit=(x,y,z,i,z')={hit}, len={len(P)}, path={path}")
        for idx, (re, rs) in enumerate(P, 1):
            print(f"    {idx:2d}: {list(re)}/{rs}")

if __name__ == "__main__":
    search("Floor.F", dc.FLOOR_F, max_len=26, max_nodes=60000)
    search("bare(2)", make_bare(2), max_len=28, max_nodes=60000)
    search("bare(3)", make_bare(3), max_len=30, max_nodes=60000)
