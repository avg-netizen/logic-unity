#!/usr/bin/env python3
"""
Independent from-scratch finite-model & counterexample check for AstraA9's
Book / G grammar and SmallClosure clauses (A-R795, BRIEF-2).

Implemented directly from the mathematical definitions in:
  - lean/LogicUnity/Lanes/AstraA9/Grammar.lean
  - lean/LogicUnity/Lanes/AstraA9/Single.lean
  - tracks/A-reflection-algebra/notes/A-R793.md & A-R795.md

No project Python scripts (blp.py, check.py, etc.) were copied or imported.
"""

from collections import defaultdict, Counter
import json

# ---------------------------------------------------------------------------
# 1. Core Grammar Definitions (from Grammar.lean)
# ---------------------------------------------------------------------------

def w4(x, y, k):
    return ((x, y, k, k + 1), 1)

def w5(x, y, z, k):
    return ((x, y, z, k, k + 1), 2)

def w6(x, y, z, j, k):
    return ((x, y, z, j, k, k + 1), 3)

def w7(x, y, z, i):
    return ((x, y, z, i, i + 1, i + 2, i + 3), 3)

BASE = [((0, 1, 2), 1), ((0, 1, 2, 3), 1)]

def from_end(seq, m):
    return seq[-m]

def gate(r):
    entries, _ = r
    return from_end(entries, 3) if len(entries) == 6 else from_end(entries, 2)

def key_end_at(key):
    kind = key[0]
    if kind == "link":
        return key[2]
    elif kind == "level":
        return key[3]
    elif kind == "aim":
        return key[1]
    raise ValueError(kind)

def key_bound(key):
    kind = key[0]
    if kind in ("link", "level"):
        return key_end_at(key) + 1
    elif kind == "aim":
        return key[1]
    raise ValueError(kind)

def points(H, x, y):
    for entries, step in H:
        if len(entries) == 6 and step == 3 and entries[3] == x and entries[4] == y:
            return True
    return False

def born_keys(H, r):
    entries, step = r
    out = []
    if len(entries) == 4 and step == 1:
        x, y, k, _ = entries
        if (x, y, k) == (0, 1, 2):
            out.append(("level", 0, 1, 2))
        if points(H, x, y):
            out.append(("level", x, y, k))
            out.append(("aim", k))
    elif len(entries) == 5 and step == 2:
        x, y, z, k, _ = entries
        out.append(("aim", k))
    elif len(entries) == 6 and step == 3:
        x, y, z, j, k, _ = entries
        out.append(("aim", k))
        out.append(("link", j, k))
    return out

def compute_live(P):
    """Exact Live(P) set of keys."""
    live = set()
    for idx, r in enumerate(P):
        H = P[:idx]
        addr = idx + 1
        g = gate(r)
        # Filter surviving keys
        live = {a for a in live if key_bound(a) <= g}
        # Add newly born keys whose endAt == addr
        for a in born_keys(H, r):
            if key_end_at(a) == addr:
                live.add(a)
    return live

def is_last_root(P):
    if not P:
        return None
    entries, step = P[-1]
    if len(entries) == 5 and step == 2:
        x, y, z, i, _ = entries
        if len(P) == i:
            return (x, y, z, i)
    return None

def legal_lines(P):
    """Return list of (kind, row) for all Line P r."""
    k = len(P) + 1
    live = compute_live(P)
    res = []
    links = sorted(a for a in live if a[0] == "link")
    levels = sorted(a for a in live if a[0] == "level")
    aims = sorted(a for a in live if a[0] == "aim")

    for _, x, y in links:
        res.append(("entry", w4(x, y, k)))
    for _, x, y, z in levels:
        res.append(("root", w5(x, y, z, k)))
    for _, x, y, z in levels:
        for _, j in aims:
            if z < j:
                res.append(("node", w6(x, y, z, j, k)))
    lr = is_last_root(P)
    if lr is not None:
        _, _, z, i = lr
        res.append(("pair", w4(z, i, i + 1)))
    return res

def is_book(P):
    """Verify P is in Book inductively."""
    if len(P) < 2 or P[:2] != BASE:
        return False
    for idx in range(2, len(P)):
        pref = P[:idx]
        r = P[idx]
        if all(r != row for _, row in legal_lines(pref)):
            return False
    return True

def classify_row_in_book(P, idx):
    """Return the Line constructor ('base', 'entry', 'root', 'node', 'pair') for P[idx]."""
    if idx < 2:
        return "base"
    pref = P[:idx]
    r = P[idx]
    for kind, row in legal_lines(pref):
        if row == r:
            return kind
    return "INVALID"

# ---------------------------------------------------------------------------
# 2. Exact M-Step Rules (from Single.lean & A-R793/A-R795)
# ---------------------------------------------------------------------------

def single_map(x, y, t, k, n):
    if n < x:
        return n
    elif n == x:
        return t
    elif n >= y:
        return n - y + k
    else:
        raise ValueError(f"Unsupported entry {n} in ({x}, {y})")

def double_map(x, y, z, i, n):
    # Cap w7(x,y,z,i) at address i+2 copies rows z..i-1 with x->i, y->i+1, >=z -> n - z + (i+2)
    if n < x:
        return n
    elif n == x:
        return i
    elif n == y:
        return i + 1
    elif n >= z:
        return n - z + (i + 2)
    else:
        raise ValueError(f"Unsupported entry {n} in double({x},{y},{z})")

def map_row(r, fn):
    entries, step = r
    return (tuple(fn(n) for n in entries), step)

def span(P, lo, hi):
    # 1-indexed rows lo .. hi-1
    return P[lo - 1 : hi - 1]

def is_M_case(kind, r):
    """Raw.case == .M iff not a base-level root w5(0,1,2,k) or base-level node w6(0,1,2,j,k)."""
    entries, step = r
    if kind == "root" and entries[:3] == (0, 1, 2):
        return False
    if kind == "node" and entries[:3] == (0, 1, 2):
        return False
    return True

def m_step(P, kind, r):
    """
    Compute M(P ++ [r]).
    Returns (status, Q, info):
      - For entry/root/node: direct single-copy Q (a Book) or ('UNSUPPORTED', None, err).
      - For pair: first step M(P ++ [pair]) gives cap-terminated G:
            H ++ [w5(x,y,z,i), w6(x,y,z,i,i+1), w7(x,y,z,i)]
        and second step M_cap gives the Book:
            H ++ [w5(x,y,z,i), w6(x,y,z,i,i+1)] ++ map(double_map, span(P, z, i))
        We return the compound Book Q after M_cap so we can compare Book -> Book.
    """
    entries, step = r
    k = len(P) + 1
    if kind == "entry":
        x, y, kk, _ = entries
        assert kk == k
        seg = span(P, y, k)
        try:
            copied = [map_row(row, lambda n: single_map(x, y, y, k, n)) for row in seg]
        except ValueError as e:
            return ("UNSUPPORTED", None, str(e))
        return ("OK", P + copied, {"copied_len": len(copied), "src_span": (y, k)})

    elif kind == "root":
        x, y, z, kk, _ = entries
        assert kk == k
        seg = span(P, y, z)
        try:
            copied = [map_row(row, lambda n: single_map(x, y, z, k, n)) for row in seg]
        except ValueError as e:
            return ("UNSUPPORTED", None, str(e))
        return ("OK", P + copied, {"copied_len": len(copied), "src_span": (y, z)})

    elif kind == "node":
        x, y, z, j, kk, _ = entries
        assert kk == k
        seg = span(P, y, z)
        try:
            copied = [map_row(row, lambda n: single_map(x, y, j, k, n)) for row in seg]
        except ValueError as e:
            return ("UNSUPPORTED", None, str(e))
        return ("OK", P + copied, {"copied_len": len(copied), "src_span": (y, z)})

    elif kind == "pair":
        z, i, i1, _ = entries
        assert i == len(P) and i1 == i + 1
        x, y, z2, i2, _ = P[-1][0]
        assert z == z2 and i == i2
        # Step 1 (completion): H ++ [w5(x,y,z,i), w6(x,y,z,i,i+1), w7(x,y,z,i)]
        frame_prefix = P + [w6(x, y, z, i, i + 1)]
        # Step 2 (M on cap w7(x,y,z,i)): copies rows z .. i-1 (i.e. span(P, z, i))
        seg = span(P, z, i)
        try:
            copied = [map_row(row, lambda n: double_map(x, y, z, i, n)) for row in seg]
        except ValueError as e:
            return ("UNSUPPORTED", None, str(e))
        return ("OK", frame_prefix + copied, {"copied_len": len(copied) + 1, "src_span": (z, i)})

    raise ValueError(kind)

# ---------------------------------------------------------------------------
# 3. Structural Metrics (Live-set cardinalities & level-nesting depth)
# ---------------------------------------------------------------------------

def level_depths(P):
    """
    Compute nesting depth of each level(x,y,z) appearing in P:
      depth(0,1,2) = 0
      depth(x,y,z) = depth(a,b,c) + 1 where row y is w6(a,b,c,x,y).
    """
    depths = {(0, 1, 2): 0}
    for idx, (entries, step) in enumerate(P):
        if len(entries) == 4 and step == 1 and idx >= 2:
            x, y, k, _ = entries
            # check if row y (1-indexed -> idx y-1) is w6(a,b,c,x,y)
            if 1 <= y <= len(P):
                ry_e, ry_s = P[y - 1]
                if len(ry_e) == 6 and ry_s == 3 and ry_e[3] == x and ry_e[4] == y:
                    parent_lvl = (ry_e[0], ry_e[1], ry_e[2])
                    depths[(x, y, k)] = depths.get(parent_lvl, -1) + 1
    return depths

def metrics(P):
    live = compute_live(P)
    n_link = sum(1 for a in live if a[0] == "link")
    n_level = sum(1 for a in live if a[0] == "level")
    n_aim = sum(1 for a in live if a[0] == "aim")
    depths = level_depths(P)
    live_lvl_depths = sorted(depths.get(a[1:], -1) for a in live if a[0] == "level")
    max_live_depth = max(live_lvl_depths) if live_lvl_depths else -1
    max_all_depth = max(depths.values()) if depths else 0
    return {
        "len": len(P),
        "live_total": len(live),
        "live_level": n_level,
        "live_link": n_link,
        "live_aim": n_aim,
        "max_live_depth": max_live_depth,
        "max_all_depth": max_all_depth,
        "live_lvl_depths": tuple(live_lvl_depths),
    }

def fmt_pat(P):
    return " ".join(f"{list(e)}/{s}" for e, s in P)

# ---------------------------------------------------------------------------
# 4. Exhaustive Enumeration of Book up to length MAX_LEN
# ---------------------------------------------------------------------------

def run_check(max_book_len=6):
    books_by_len = {2: [BASE]}
    for L in range(2, max_book_len):
        nxt = []
        for P in books_by_len[L]:
            for kind, r in legal_lines(P):
                nxt.append(P + [r])
        books_by_len[L + 1] = nxt

    print(f"=== EXHAUSTIVE BOOK ENUMERATION (lengths 2..{max_book_len}) ===")
    for L in range(2, max_book_len + 1):
        print(f"  Length {L}: {len(books_by_len[L])} Book patterns")

    stats = defaultdict(Counter)
    witnesses = {}

    for L in range(2, max_book_len + 1):
        for P in books_by_len[L]:
            mP = metrics(P)
            for kind, r in legal_lines(P):
                if not is_M_case(kind, r):
                    stats[kind]["non_M_skipped"] += 1
                    continue
                stats[kind]["M_total"] += 1
                status, Q, info = m_step(P, kind, r)
                if status != "OK":
                    stats[kind]["unsupported"] += 1
                    key = (kind, "unsupported")
                    if key not in witnesses:
                        witnesses[key] = (P, r, None, info)
                    continue
                if not is_book(Q):
                    stats[kind]["left_Book"] += 1
                    key = (kind, "left_Book")
                    if key not in witnesses:
                        witnesses[key] = (P, r, Q, info)
                    continue

                stats[kind]["stayed_Book"] += 1
                mQ = metrics(Q)

                # Check monotonicity of candidate Live-based measures
                if mQ["live_total"] > mP["live_total"]:
                    stats[kind]["live_total_inc"] += 1
                    key = (kind, "live_total_inc")
                    if key not in witnesses:
                        witnesses[key] = (P, r, Q, (mP, mQ))
                elif mQ["live_total"] == mP["live_total"]:
                    stats[kind]["live_total_eq"] += 1
                else:
                    stats[kind]["live_total_dec"] += 1

                if mQ["live_level"] > mP["live_level"]:
                    stats[kind]["live_level_inc"] += 1
                    key = (kind, "live_level_inc")
                    if key not in witnesses:
                        witnesses[key] = (P, r, Q, (mP, mQ))
                elif mQ["live_level"] == mP["live_level"]:
                    stats[kind]["live_level_eq"] += 1
                else:
                    stats[kind]["live_level_dec"] += 1

                if mQ["max_live_depth"] > mP["max_live_depth"]:
                    stats[kind]["max_live_depth_inc"] += 1
                    key = (kind, "max_live_depth_inc")
                    if key not in witnesses:
                        witnesses[key] = (P, r, Q, (mP, mQ))
                elif mQ["max_live_depth"] == mP["max_live_depth"]:
                    stats[kind]["max_live_depth_eq"] += 1
                else:
                    stats[kind]["max_live_depth_dec"] += 1

                if mQ["len"] > len(P) + 1:
                    stats[kind]["len_strictly_grew_past_Pr"] += 1

                # Check genuine self-recursion: does the newly appended tail Q[len(P):]
                # contain a row of the SAME Line kind (and with M-case)?
                tail_kinds = [classify_row_in_book(Q, i) for i in range(len(P), len(Q))]
                tail_m_kinds = [
                    classify_row_in_book(Q, i)
                    for i in range(len(P), len(Q))
                    if is_M_case(classify_row_in_book(Q, i), Q[i])
                ]
                if kind in tail_m_kinds:
                    stats[kind]["self_recursive_M_in_tail"] += 1
                    key = (kind, "self_recursive_M_in_tail")
                    if key not in witnesses:
                        witnesses[key] = (P, r, Q, {"tail_kinds": tail_kinds, "tail_m_kinds": tail_m_kinds})

                # Also check which M-clauses appear in the tail at all
                for tk in set(tail_m_kinds):
                    stats[kind][f"tail_has_M_{tk}"] += 1

    print("\n=== CLAUSE-BY-CLAUSE M-STEP AUDIT ON BOOK ===")
    for kind in ("entry", "root", "node", "pair"):
        print(f"\nClause: {kind.upper()}")
        for k, v in sorted(stats[kind].items()):
            print(f"  {k}: {v}")

    print("\n=== MINIMAL CONCRETE WITNESSES ===")
    for (kind, tag), data in sorted(witnesses.items()):
        P, r, Q, extra = data
        print(f"\n[{kind.upper()} :: {tag}]")
        print(f"  P (len {len(P)}): {fmt_pat(P)}")
        print(f"  r: {list(r[0])}/{r[1]}")
        if Q is not None:
            print(f"  Q (len {len(Q)}): {fmt_pat(Q)}")
        print(f"  extra: {extra}")

if __name__ == "__main__":
    run_check(max_book_len=8)
