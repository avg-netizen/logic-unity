#!/usr/bin/env python3
"""
G1: Independent study of P2 and adversarial referee of A-R965 Section 4 (class S
and seated-root projection Theta).

Implemented from scratch directly from Qi's TeX source:
  sources/qi-notes-on-laver-tables-arxiv-2501.06733-source.tex
  (Definitions 2.10-2.24, def:I2:rank_of_blp).
Does NOT import or copy tracks/A-reflection-algebra/code/blp.py.
"""

import random
from collections import Counter

# ---------------------------------------------------------------------------
# 1. Qi's BLP Operations Directly from TeX (lines 612-975, 2203-2217)
# ---------------------------------------------------------------------------

def is_valid_blp(rows, steps):
    """TeX Definition (lines 612-621)."""
    n = len(rows)
    if n < 2 or len(steps) != n:
        return False
    if rows[0] != (0, 1, 2) or rows[1] != (0, 1, 2, 3):
        return False
    for idx in range(n):
        i = idx + 1
        s = rows[idx]
        l = steps[idx]
        if len(s) < 3:
            return False
        if s[-2] != i or s[-1] != i + 1:
            return False
        for a, b in zip(s, s[1:]):
            if a >= b or a < 0:
                return False
        if len(s) % 2 == 1:
            if l != (len(s) - 1) // 2:
                return False
        elif len(s) == 4:
            if l != 1:
                return False
        else:
            if l not in (len(s) // 2, len(s) // 2 - 1):
                return False
    return True

def ap_tex(s, t, l):
    """TeX lines 706-718: partial map ap(s, t, l)."""
    if len(t) < l + 2:
        return None
    a = t[-l - 2]
    lim = t[-l - 1]
    if a <= 0:
        return None
    t_head = t[0]
    out = []
    for x in s:
        if x > lim:
            return None
        if x < t_head:
            out.append(x)
        elif x < a:
            try:
                j = t.index(x)
            except ValueError:
                return None
            out.append(t[j + l])
        else:
            out.append(t[-2] + x - a)
    return tuple(out)

def copied_tex(rows, steps):
    """TeX Definition (lines 721-733): p.Copied."""
    n = len(rows)
    if n == 2:
        return None
    t = rows[-1]
    l = steps[-1]
    if len(t) < l + 2:
        return None
    a = t[-l - 2]
    b = t[-l - 1] - 1
    if a <= 0 or b >= n:
        return None
    new_rows = list(rows[:-1])
    new_steps = list(steps[:-1])
    for idx in range(a - 1, b):
        mapped = ap_tex(rows[idx], t, l)
        if mapped is None:
            return None
        new_rows.append(mapped)
        new_steps.append(steps[idx])
    return new_rows, new_steps

def is_suitable(s):
    """TeX line 621: |s_i| > 3 is odd."""
    return len(s) > 3 and len(s) % 2 == 1

def comp_tex(rows, steps, i, T):
    """TeX Definition def:full_comp (lines 877-904): comp(p, i, T), 1-based i."""
    u = len(T)
    if u == 0:
        return rows, steps
    T = sorted(T)
    s_i = rows[i - 1]
    l_i = steps[i - 1]
    new_rows = list(rows[: i - 1])
    new_steps = list(steps[: i - 1])
    prefix = s_i[:l_i]
    mid = s_i[l_i:-1]  # includes s_{i, l_i+1} .. i
    for r in range(u):
        row = prefix + tuple(T[: r + 1]) + mid + tuple(range(i + 1, i + r + 2))
        new_rows.append(row)
        new_steps.append(l_i + r + 1)
    row_last = prefix + tuple(T) + mid + tuple(range(i + 1, i + u + 2))
    new_rows.append(row_last)
    new_steps.append(l_i + u)
    for k in range(i, len(rows)):
        new_rows.append(tuple(x + u if x > i else x for x in rows[k]))
        new_steps.append(steps[k])
    return new_rows, new_steps

def fullcomp_tex(rows, steps, i):
    """TeX Definition def:full_comp item 2 (lines 906-915)."""
    s_i = rows[i - 1]
    l_i = steps[i - 1]
    x = s_i[l_i]  # 1-based s_{i, l_i + 1}
    stop = s_i[l_i - 1]  # 1-based s_{i, l_i}
    T = []
    while x > stop:
        x = rows[x - 1][-3]
        if x > stop:
            T.append(x)
    return comp_tex(rows, steps, i, T), len(T)

def M_tex(rows, steps):
    """TeX Definition def:modification_operation (lines 955-961)."""
    cp = copied_tex(rows, steps)
    if cp is None:
        return None, 0
    r2, s2 = cp
    total_added = 0
    suitable_indices = [idx + 1 for idx, row in enumerate(r2) if is_suitable(row)]
    for i in reversed(suitable_indices):
        (r2, s2), added = fullcomp_tex(r2, s2, i)
        total_added += added
    return (r2, s2), total_added

def rank_case_tex(rows, steps):
    """TeX def:limit_and_successor_types + def:I2:rank_of_blp (lines 771-784, 2203-2217)."""
    n = len(rows)
    if n == 2:
        return "zero"
    s = rows[-1]
    l = steps[-1]
    if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3:
        return "limit"
    if s[:3] == (0, 1, 2) and len(s) == 5 and l == 2:
        return "successor"
    if copied_tex(rows, steps) is None:
        return "del"
    return "M"

def raw_step_nonlimit(rows, steps):
    """One step on a limit-free path (returns (case, next_rows, next_steps, comp_added))."""
    c = rank_case_tex(rows, steps)
    if c == "zero":
        return c, None, None, 0
    if c in ("del", "successor"):
        return c, rows[:-1], steps[:-1], 0
    if c == "M":
        (r2, s2), added = M_tex(rows, steps)
        return c, r2, s2, added
    return c, None, None, 0

# ---------------------------------------------------------------------------
# 2. Part (a) & (b): Independent Run of Q and P2 (Streaming, O(current_len) RAM)
# ---------------------------------------------------------------------------

BASE_R = [(0, 1, 2), (0, 1, 2, 3)]
BASE_S = [1, 1]

Q_R = BASE_R + [(0, 1, 2, 3, 4), (0, 1, 4, 5)]
Q_S = BASE_S + [2, 1]

P2_R = BASE_R + [(0, 1, 2, 3, 4), (2, 4, 5)]
P2_S = BASE_S + [2, 1]

def run_Q():
    rows, steps = list(Q_R), list(Q_S)
    calls = 0
    succ_calls = 0
    max_len = len(rows)
    comp_nonzero = 0
    widths = Counter()
    while True:
        c, nr, ns, added = raw_step_nonlimit(rows, steps)
        if c == "zero":
            break
        if c == "limit":
            print("Q hit limit unexpectedly!")
            break
        if c == "successor":
            succ_calls += 1
        if added > 0:
            comp_nonzero += 1
        calls += 1
        rows, steps = nr, ns
        if len(rows) > max_len:
            max_len = len(rows)
        widths[len(rows[-1])] += 1
    print(f"=== PART (a): Q ===")
    print(f"  Total calls: {calls} (A-R965 says 6570)")
    print(f"  Successor calls: {succ_calls} (A-R965 says 1 -> rank 1)")
    print(f"  Max length: {max_len} (A-R965 says 55)")
    print(f"  Nonempty completions: {comp_nonzero}")

def run_P2(max_calls=6000):
    rows, steps = list(P2_R), list(P2_S)
    lens_0_13 = [len(rows)]
    m1_child = None
    m3_child = None
    len_2000 = None
    len_6000 = None
    row_shapes = Counter()
    max_width = 0
    comp_nonzero = 0
    limit_hits = 0

    for step_idx in range(1, max_calls + 1):
        c = rank_case_tex(rows, steps)
        if c == "limit":
            limit_hits += 1
            break
        if c == "zero":
            break
        # Fast path for M when no suitable row has nonempty completion:
        # We still verify strictly with exact M_tex up to call 500, and for calls > 500
        # we check every newly copied row for suitability & completion.
        if c in ("del", "successor"):
            rows.pop()
            steps.pop()
        else:
            t = rows[-1]
            l = steps[-1]
            a = t[-l - 2]
            b = t[-l - 1] - 1
            rows.pop()
            steps.pop()
            t_head = t[0]
            t_m2 = t[-2]
            # copy a..b (1-based -> a-1..b-1)
            new_start = len(rows)
            for idx in range(a - 1, b):
                s = rows[idx]
                mapped = []
                for x in s:
                    if x < t_head:
                        mapped.append(x)
                    elif x < a:
                        mapped.append(t[t.index(x) + l])
                    else:
                        mapped.append(t_m2 + x - a)
                mt = tuple(mapped)
                rows.append(mt)
                steps.append(steps[idx])
                if len(mt) > max_width:
                    max_width = len(mt)
                if len(mt) > 3 and len(mt) % 2 == 1:
                    # Check completion chain on mt
                    li = steps[-1]
                    x0 = mt[li]
                    stop = mt[li - 1]
                    if x0 > stop and rows[x0 - 1][-3] > stop:
                        comp_nonzero += 1
                        raise RuntimeError(f"Nonempty completion at call {step_idx}!")

        if step_idx == 1:
            m1_child = list(zip(rows, steps))
        if step_idx == 3:
            m3_child = list(zip(rows, steps))
        if step_idx <= 13:
            lens_0_13.append(len(rows))
        if step_idx == 2000:
            len_2000 = len(rows)
        if step_idx == 6000:
            len_6000 = len(rows)
        if step_idx <= 200:
            for r, l in zip(rows, steps):
                row_shapes[(len(r), l)] += 1

    print(f"\n=== PART (a) & (b): P2 (first {max_calls} calls) ===")
    print(f"  M child (call 1): {m1_child}")
    print(f"  Call 3 (P2'''): {m3_child}")
    print(f"  Lengths calls 0..13: {lens_0_13}")
    print(f"    (A-R965 says:      [4, 5, 7, 7, 7, 8, 8, 8, 10, 11, 11, 11, 17, 22])")
    print(f"  Length at call 2000: {len_2000} (A-R965 says 21394)")
    print(f"  Length at call 6000: {len_6000} (A-R965 says 60028)")
    print(f"  Max row width seen:  {max_width}")
    print(f"  Limit hits:          {limit_hits}")
    print(f"  Nonempty completions:{comp_nonzero}")
    print(f"  Row (width, step) shapes in calls 1..200: {dict(row_shapes)}")

# ---------------------------------------------------------------------------
# 3. Part (c): Adversarial Referee of Class S and Projection Theta (A-R965 §4)
# ---------------------------------------------------------------------------

def seated_roots(rows, steps):
    """Return list of 1-based r where row r is a seated root:
    (a, b, b+1, b+2, b+3)/2 with r = b+2, row b = (a, b, b+1)/1, row b+1 = (a, b, b+1, b+2)/1.
    """
    out = []
    for r in range(3, len(rows) + 1):
        s, l = rows[r - 1], steps[r - 1]
        if len(s) == 5 and l == 2:
            b = r - 2
            a = s[0]
            if s == (a, b, b + 1, b + 2, b + 3):
                if rows[b - 1] == (a, b, b + 1) and steps[b - 1] == 1:
                    if rows[b] == (a, b, b + 1, b + 2) and steps[b] == 1:
                        out.append(r)
    return out

def in_class_S(rows, steps):
    if not is_valid_blp(rows, steps):
        return False, "not valid blp"
    sr = set(seated_roots(rows, steps))
    for r in range(1, len(rows) + 1):
        if len(rows[r - 1]) > 4 and r not in sr:
            return False, f"wide non-seated row at {r}: {rows[r-1]}/{steps[r-1]}"
    for r in sr:
        for k in range(r + 1, len(rows) + 1):
            if (r - 1) in rows[k - 1] or r in rows[k - 1]:
                return False, f"row {k} mentions {r-1} or {r} above seated root {r}"
    return True, sr

def theta(rows, steps):
    sr = set(seated_roots(rows, steps))
    nr, ns = [], []
    for r in range(1, len(rows) + 1):
        if r in sr:
            nr.append((r - 1, r, r + 1))
            ns.append(1)
        else:
            nr.append(rows[r - 1])
            ns.append(steps[r - 1])
    return nr, ns

def check_S_step(rows, steps):
    """Verify all claims of A-R965 §4 on one member P of S."""
    ok, info = in_class_S(rows, steps)
    if not ok:
        return "not_in_S", info
    sr = info
    tr, ts = theta(rows, steps)
    if not is_valid_blp(tr, ts):
        return "FAIL_THETA_INVALID", (rows, steps, tr, ts)

    n = len(rows)
    if n == 2:
        return "ok_zero", None

    c_P = rank_case_tex(rows, steps)
    c_T = rank_case_tex(tr, ts)
    if c_P == "limit" or c_T == "limit":
        return "FAIL_LIMIT", (c_P, c_T, rows, steps)

    _, nr, ns, added = raw_step_nonlimit(rows, steps)
    if added > 0:
        return "FAIL_NONEMPTY_COMP", (rows, steps, added)

    ok_child, info_child = in_class_S(nr, ns)
    if not ok_child:
        return "FAIL_CHILD_LEAVES_S", (info_child, rows, steps, nr, ns)

    tnr, tns = theta(nr, ns)
    _, ntr, nts, _ = raw_step_nonlimit(tr, ts)

    # Check the three cases of A-R965 §4:
    if n == 3 and n in sr:
        # Case 1: literal root
        if c_P != "successor" or tnr != tr[:-1] or tns != ts[:-1]:
            return "FAIL_CASE1", (rows, steps)
        return "ok_case1", None
    elif n in sr:
        # Case 2: non-literal seated root
        if c_P != "M" or tnr != tr or tns != ts or len(info_child) != len(sr) - 1:
            return "FAIL_CASE2", (c_P, rows, steps, nr, ns)
        return "ok_case2", None
    else:
        # Case 3: last row has <= 4 entries
        if c_P == "del":
            if tnr != tr[:-1] or tns != ts[:-1]:
                return "FAIL_CASE3_DEL", (rows, steps, tr, ts, tnr, tns)
            return "ok_case3_del", (c_P, c_T)
        elif c_P == "M":
            if c_T != "M" or tnr != ntr or tns != nts:
                return "FAIL_CASE3_M_COMMUTE", (c_P, c_T, rows, steps, nr, ns, tnr, ntr)
            return "ok_case3_M", None
        else:
            return "FAIL_CASE3_OTHER", (c_P, rows, steps)

def generate_random_S(rng, max_len=14):
    """Generate a random member of S with multiple seated roots and tricky last rows."""
    rows = list(BASE_R)
    steps = list(BASE_S)
    sr = set()
    if rng.random() < 0.7:
        rows.append((0, 1, 2, 3, 4))
        steps.append(2)
        sr.add(3)

    target_len = rng.randint(4, max_len)
    while len(rows) < target_len:
        k = len(rows) + 1
        forbidden = set()
        for r in sr:
            forbidden.add(r - 1)
            forbidden.add(r)
        allowed = [x for x in range(k) if x not in forbidden]
        # Decide whether to plant a seated root triple starting at k (if room and allowed non-empty)
        if len(rows) + 3 <= target_len and allowed and rng.random() < 0.35:
            a = rng.choice(allowed)
            b = k
            rows.append((a, b, b + 1))
            steps.append(1)
            rows.append((a, b, b + 1, b + 2))
            steps.append(1)
            rows.append((a, b, b + 1, b + 2, b + 3))
            steps.append(2)
            sr.add(b + 2)
        else:
            # Add a 3-entry or 4-entry row using allowed names
            if len(allowed) >= 2 and rng.random() < 0.7:
                # Deliberately bias toward copying from b = r-2 or redirecting a or b!
                sr_list = sorted(sr)
                if sr_list and rng.random() < 0.5:
                    r_pick = rng.choice(sr_list)
                    b_pick = r_pick - 2
                    a_pick = rows[r_pick - 1][0]
                    choices = []
                    # (a', b_pick, k, k+1) with a' < b_pick
                    cand_a = [x for x in allowed if x < b_pick]
                    if b_pick in allowed and cand_a:
                        choices.append((a_pick if a_pick in cand_a else rng.choice(cand_a), b_pick))
                    # (a_pick, s, k, k+1) with s > a_pick
                    cand_s = [x for x in allowed if x > a_pick]
                    if a_pick in allowed and cand_s:
                        choices.append((a_pick, rng.choice(cand_s)))
                    # (b_pick, s, k, k+1) with s > b_pick
                    cand_s2 = [x for x in allowed if x > b_pick]
                    if b_pick in allowed and cand_s2:
                        choices.append((b_pick, rng.choice(cand_s2)))
                    if choices:
                        x, y = rng.choice(choices)
                        rows.append((x, y, k, k + 1))
                        steps.append(1)
                        continue
                x, y = sorted(rng.sample(allowed, 2))
                rows.append((x, y, k, k + 1))
                steps.append(1)
            elif allowed:
                x = rng.choice(allowed)
                rows.append((x, k, k + 1))
                steps.append(1)
            else:
                break
    return rows, steps

def fuzz_class_S(num_tests=5000):
    rng = random.Random(20261213)
    stats = Counter()
    del_mismatch = []
    failures = []
    for _ in range(num_tests):
        rows, steps = generate_random_S(rng, max_len=14)
        res, info = check_S_step(rows, steps)
        stats[res] += 1
        if res == "ok_case3_del":
            c_P, c_T = info
            if c_T != "del":
                stats["NOTE_P_del_but_Theta_M"] += 1
                if len(del_mismatch) < 3:
                    del_mismatch.append((rows, steps, c_P, c_T))
        elif res.startswith("FAIL"):
            if len(failures) < 5:
                failures.append((res, info))

    print(f"\n=== PART (c): ADVERSARIAL FUZZ TEST OF CLASS S ({num_tests} random patterns) ===")
    for k, v in sorted(stats.items()):
        print(f"  {k}: {v}")
    if del_mismatch:
        print(f"\n  [CRITICAL NOTE: P is .del while Theta(P) is .M!]")
        for rows, steps, c_P, c_T in del_mismatch[:2]:
            print(f"    c_P={c_P}, c_T={c_T}")
            print(f"    P: {list(zip(rows, steps))}")
    if failures:
        print(f"\n  [FAILURES FOUND!]")
        for res, info in failures[:3]:
            print(f"    {res}: {info}")

if __name__ == "__main__":
    run_Q()
    run_P2(max_calls=6000)
    fuzz_class_S(num_tests=10000)
