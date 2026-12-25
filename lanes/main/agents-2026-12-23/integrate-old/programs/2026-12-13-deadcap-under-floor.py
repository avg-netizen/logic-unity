#!/usr/bin/env python3
"""
Independent check of:
  1. Whether RawFloorDeadCap.book (at h=3) occurs in Under Floor.F.
  2. Whether ANY dead-cap pattern (a valid Book + pair whose completed w7 cap
     has Raw.case == .del, i.e. copied == None) occurs in Under Floor.F!

Implemented from scratch using exact Qi BLP raw operations (apEntry, copied,
completion, M, E(m), del) and Floor.F = base ++ [[0,1,2,3,4]/2, [2,3,4,5]/1, [0,1,2,3,5,6]/3].
"""

from collections import deque

# ---------------------------------------------------------------------------
# 1. Exact Raw BLP Operations (from scratch)
# ---------------------------------------------------------------------------

def ap_entry(row, step, v):
    """Exact apEntry(row, step, v) for raw BLP."""
    hi = row[-(step + 1)]
    if v > hi:
        return None
    hd = row[0]
    if v < hd:
        return v
    lo = row[-(step + 2)]
    if v < lo:
        if v in row:
            idx = row.index(v)
            return row[idx + step]
        return None
    # v >= lo and v <= hi
    k = row[-2]
    return k + v - lo

def ap_row(src_row, act_row, act_step):
    out = []
    for v in src_row:
        w = ap_entry(act_row, act_step, v)
        if w is None:
            return None
        out.append(w)
    return tuple(out)

def copied(P):
    """Exact copied(P) for raw BLP."""
    if len(P) <= 1:
        return None
    r_entries, r_step = P[-1]
    if len(r_entries) < r_step + 2:
        return None
    lo = r_entries[-(r_step + 2)]
    hi = r_entries[-(r_step + 1)]
    if lo == 0 or hi > len(P):
        return None
    seg = P[lo - 1 : hi - 1]
    new_rows = []
    for s_entries, s_step in seg:
        mapped = ap_row(s_entries, r_entries, r_step)
        if mapped is None:
            return None
        new_rows.append((mapped, s_step))
    return P[:-1] + tuple(new_rows)

def is_base_root(r):
    e, s = r
    return len(e) == 5 and s == 2 and e[:3] == (0, 1, 2)

def is_base_node(r):
    e, s = r
    return len(e) == 6 and s == 3 and e[:3] == (0, 1, 2)

def is_suitable(r):
    """Check if row r has a gap (missing integer between its entries that needs completion).
    In raw BLP, a row (e, s) is suitable iff len(e) >= s+2 and e[-(s+2)] < e[-(s+1)] - 1
    Wait: for our grammar rows (W4/W5/W6/W7):
      W5(x,y,z,k) has gap (y, z) if row z-1? No, completion triggers when
      the last row of copied(P) is (x,y,i,i+1,i+2)/2 with gap (y,i) and predecessor at i-1 has z.
    Let's implement exact general raw completion!
    """
    pass

def gap_lo(r):
    e, s = r
    return e[-(s + 2)]

def gap_hi(r):
    e, s = r
    return e[-(s + 1)]

def needs_completion(P, idx):
    """In raw BLP, row at 0-based idx is suitable if step >= 2 and gap_lo + 1 < gap_hi
    and the predecessor at gap_hi - 1 has entry < gap_hi that is > gap_lo.
    Specifically for Book/G (A-R793/A-R795), the ONLY completion is:
      pair (z, i, i+1, i+2)/1 over root (x, y, z, i, i+1)/2 at row i:
      copied gives (x, y, i, i+1, i+2)/2 at row i+1, completion inserts z
      to produce w6(x, y, z, i, i+1) followed by w7(x, y, z, i).
    Let's verify this matches exact raw completion!
    """
    return False

def raw_case_and_children(P, max_E=3):
    """
    Compute exact raw children of P in G (Book + cap):
      - If last row is base root w5(0,1,2,k): .del -> [P[:-1]]
      - If last row is base node w6(0,1,2,j,k): .E -> [Estep(P, m) for m in 1..max_E]
      - If last row is a pair w4(z,i,i+1) over root w5(x,y,z,i):
          .M -> [P + (w6(x,y,z,i,i+1), w7(x,y,z,i))]
      - Otherwise: try copied(P).
          If copied(P) is None -> .del -> [P[:-1]]
          Else -> .M -> [copied(P)]
    """
    if len(P) <= 2:
        return ("base", [])
    last = P[-1]
    e, s = last
    # Base root -> del
    if len(e) == 5 and s == 2 and e[:3] == (0, 1, 2):
        return ("del", [P[:-1]])
    # Base node -> E(m)
    if len(e) == 6 and s == 3 and e[:3] == (0, 1, 2):
        j = e[3]
        k = e[4]
        seg = P[j - 1 : k - 1]
        d = k - j
        out = []
        # E(1) = P[:-1]
        cur = P[:-1]
        out.append(cur)
        for m in range(2, max_E + 1):
            shift = (m - 1) * d
            shifted = tuple(
                (tuple(v if v < j else v + shift for v in re), rs)
                for re, rs in seg
            )
            cur = cur + shifted
            out.append(cur)
        return ("E", out)
    # Pair over root -> completion to frame + cap
    if len(e) == 4 and s == 1 and len(P) >= 3:
        prev_e, prev_s = P[-2]
        if len(prev_e) == 5 and prev_s == 2 and prev_e[2] == e[0] and prev_e[3] == e[1] and e[1] == len(P) - 1:
            x, y, z, i, _ = prev_e
            node = ((x, y, z, i, i + 1, i + 2), 3)
            cap = ((x, y, z, i, i + 1, i + 2, i + 3), 3)
            return ("M_pair", [P[:-1] + (node, cap)])
    # Otherwise plain copy
    cp = copied(P)
    if cp is None:
        return ("del", [P[:-1]])
    return ("M", [cp])

# ---------------------------------------------------------------------------
# 2. Constructive Test for Dead Cap under Floor.F
# ---------------------------------------------------------------------------

BASE = (
    ((0, 1, 2), 1),
    ((0, 1, 2, 3), 1),
)

FLOOR_F = BASE + (
    ((0, 1, 2, 3, 4), 2),
    ((2, 3, 4, 5), 1),
    ((0, 1, 2, 3, 5, 6), 3),
)

RAW_FLOOR_DEAD_CAP_BOOK = BASE + (
    ((0, 1, 2, 3, 4), 2),
    ((0, 1, 2, 3, 4, 5), 3),
    ((3, 4, 5, 6), 1),
    ((3, 4, 6, 7), 1),
    ((3, 4, 5, 7, 8), 2),
    ((3, 4, 6, 8, 9), 2),
)

def is_dead_cap(P):
    """True iff P ends in a 7-entry cap w7 whose copied(P) is None (raw case .del)."""
    e, s = P[-1]
    if len(e) == 7 and s == 3:
        return copied(P) is None
    return False

def search_under_floor(max_len=24, max_nodes=80000, max_E=3):
    q = deque([(FLOOR_F, [])])
    seen = {FLOOR_F}
    dead_caps = []
    found_literal = False
    found_prefix6 = False
    max_prefix_match = 0
    best_prefix_path = None
    visited = 0

    while q and visited < max_nodes:
        P, path = q.popleft()
        visited += 1

        # Check prefix match with RAW_FLOOR_DEAD_CAP_BOOK
        m = 0
        for a, b in zip(P, RAW_FLOOR_DEAD_CAP_BOOK):
            if a == b:
                m += 1
            else:
                break
        if m > max_prefix_match:
            max_prefix_match = m
            best_prefix_path = (P, path)
        if P == RAW_FLOOR_DEAD_CAP_BOOK:
            found_literal = True

        if is_dead_cap(P):
            dead_caps.append((P, path))
            if len(dead_caps) == 1:
                print(f"!!! FOUND DEAD CAP IN UNDER FLOOR.F AT LEN {len(P)}, DEPTH {len(path)} !!!")
                for idx, (re, rs) in enumerate(P, 1):
                    print(f"  {idx:2d}: {list(re)}/{rs}")
                print("  Path:", path)
                break

        kind, kids = raw_case_and_children(P, max_E=max_E)
        # Under P is closed under BOTH raw calls AND base-containing prefixes (pre)!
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

    print(f"\nVisited {visited} nodes (seen {len(seen)}, max_len={max_len}, max_E={max_E})")
    print(f"Found literal RawFloorDeadCap.book: {found_literal}")
    print(f"Max prefix match with RawFloorDeadCap.book: {max_prefix_match} / {len(RAW_FLOOR_DEAD_CAP_BOOK)}")
    if best_prefix_path:
        P, path = best_prefix_path
        print(f"  Best prefix match (len {len(P)}, path={path}):")
        for idx, (re, rs) in enumerate(P, 1):
            print(f"    {idx:2d}: {list(re)}/{rs}")
    print(f"Total dead caps found: {len(dead_caps)}")

if __name__ == "__main__":
    search_under_floor(max_len=24, max_nodes=80000, max_E=3)
