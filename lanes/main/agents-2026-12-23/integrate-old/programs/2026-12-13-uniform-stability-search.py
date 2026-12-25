#!/usr/bin/env python3
"""
Systematic test of width-uniform Hunter-style stability degree assignments
across Floor.F, TWO_PAIR, THREE_PAIR, OUTSIDE (A-R805), and P_INIT.

Tests plain one-reflection steps (limit and completion-free M-steps) under
several candidate degree tables for entries u in s/l at address k = s[-2].
Implemented from scratch (reusing only our own raw BLP engine from
2026-12-13-twopair-stability-probe.py).
"""

import importlib.util
from collections import Counter, deque

spec = importlib.util.spec_from_file_location(
    "tp", "/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-twopair-stability-probe.py"
)
tp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tp)

THREE_PAIR = (
    ((0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 3, 4), (2, 3, 4, 5), (2, 3, 5, 6), (2, 3, 6, 7)),
    (1, 1, 2, 1, 1, 1),
)

OUTSIDE_R805 = (
    (
        (0, 1, 2),
        (0, 1, 2, 3),
        (0, 1, 2, 3, 4),
        (0, 1, 2, 3, 4, 5),
        (0, 1, 2, 5, 6),
        (0, 1, 2, 3, 4, 5, 6, 7),
        (3, 4, 5, 7, 8),
    ),
    (1, 1, 2, 3, 2, 3, 2),
)

P_INIT = (
    (
        (0, 1, 2),
        (0, 1, 2, 3),
        (0, 1, 2, 3, 4),
        (0, 1, 2, 3, 4, 5),
        (0, 1, 2, 3, 5, 6),
        (0, 1, 2, 3, 5, 6, 7),
        (0, 1, 2, 3, 5, 6, 7, 8),
    ),
    (1, 1, 2, 2, 3, 3, 3),
)

TARGETS = [
    ("Floor.F", tp.FLOOR_F, 24, 1000),
    ("TWO_PAIR", tp.TWO_PAIR, 24, 1500),
    ("THREE_PAIR", THREE_PAIR, 24, 1500),
    ("OUTSIDE_R805", OUTSIDE_R805, 24, 1500),
    ("P_INIT", P_INIT, 24, 1500),
]

def make_rule(mode):
    """
    Return a function required(rows, steps) -> list of (u, v, m).
    For a row s/l at 1-based address k = s[-2], let M = len(s) - l - 2,
    a = s[M], b = s[M+1], targets = s[M+2 : -2].
    """
    def required(rows, steps):
        out = []
        for k in range(3, len(rows) + 1):
            s, l = rows[k - 1], steps[k - 1]
            # Base successor / limit
            if s[:3] == (0, 1, 2) and len(s) == 5 and l == 2:
                out.append((2, k, 1))
                continue
            if s[:3] == (0, 1, 2) and len(s) == 6 and l == 3:
                out.append((2, k, 1))
                out.append((s[3], k, 0))
                continue
            M = len(s) - l - 2
            if M < 0:
                continue
            a = s[M]
            b = s[M + 1]
            targets = s[M + 2 : -2]
            if mode == "targets_0":
                if a > 0:
                    out.append((a, k, M))
                if b < k and b > 0:
                    out.append((b, k, M))
                for u in targets:
                    if u > 0:
                        out.append((u, k, 0))
            elif mode == "targets_inc":
                # targets[0] -> 0, targets[1] -> 1, ..., capped at M-1
                if a > 0:
                    out.append((a, k, M))
                if b < k and b > 0:
                    out.append((b, k, M))
                for idx, u in enumerate(targets):
                    if u > 0:
                        out.append((u, k, min(idx, max(0, M - 1))))
            elif mode == "targets_tail":
                # last target -> M-1, second-to-last -> M-2, ..., floored at 0
                if a > 0:
                    out.append((a, k, M))
                if b < k and b > 0:
                    out.append((b, k, M))
                nt = len(targets)
                for idx, u in enumerate(targets):
                    if u > 0:
                        deg = max(0, M - (nt - idx))
                        out.append((u, k, deg))
            elif mode == "a_M_b_M_t_0_no_base_special":
                # Purely uniform: even base root (0,1,2,k,k+1)/2 has M=1, a=1, b=2!
                if a > 0:
                    out.append((a, k, M))
                if b < k and b > 0:
                    out.append((b, k, M))
                for u in targets:
                    if u > 0:
                        out.append((u, k, 0))
            elif mode == "targets_inc_from_b":
                # b gets M, targets get 0, 1, ..., AND if b==k, a gets M
                if a > 0:
                    out.append((a, k, M))
                if b < k and b > 0:
                    out.append((b, k, M))
                for idx, u in enumerate(targets):
                    if u > 0:
                        out.append((u, k, idx))
        return out
    return required

def eval_rule(mode, name, start, max_len, budget):
    req_fn = make_rule(mode)
    q = deque([start])
    seen = {start}
    ok_cnt = 0
    fail_cnt = 0
    fail_kinds = Counter()
    first_fail = None
    checked = 0
    while q and checked < budget:
        p = q.popleft()
        rows, steps = p
        c = tp.raw_case(p)
        k = len(rows)
        t, l = rows[-1], steps[-1]

        do_check = False
        if c == "limit":
            a0, n, nxt, src0 = t[3], 0, tp.E_step(p, 1), t[3]
            tag = "limit"
            do_check = True
        elif c == "M":
            nxt, added = tp.M_step(p)
            if added == 0:
                M = len(t) - l - 2
                a0, n, src0 = t[M], M, t[M]
                tag = f"M_w{len(t)}/l{l}_M{M}"
                do_check = True

        if do_check:
            checked += 1
            req_p = req_fn(rows, steps)
            qrows, qsteps = nxt
            req_q = req_fn(qrows, qsteps)
            D = max([6, n + 2] + [m + 1 for _, _, m in req_p] + [m + 1 for _, _, m in req_q])
            cl = tp.closure(D, req_p)
            if (a0, k) not in cl[n]:
                fail_cnt += 1
                fk = (tag, "anchor_missing", n)
                fail_kinds[fk] += 1
                if first_fail is None:
                    first_fail = (fk, p, (a0, k, n))
            else:
                def term(u):
                    if u < a0:
                        return ("X", u)
                    if u < k:
                        return ("R", u)
                    return ("O", src0 + (u - k))
                bad = None
                for u, v, m in req_q:
                    (tu, u0), (tv, v0) = term(u), term(v)
                    if tu == "R" and tv == "O":
                        ok = m < n and (u0, k) in cl[m] and (v0 == a0 or (a0, v0) in cl[m])
                    else:
                        ok = (u0, v0) in cl[m]
                    if not ok:
                        bad = (f"{tu}->{tv}", (u, v, m), qrows[v - 1], qsteps[v - 1])
                        break
                if bad is None:
                    ok_cnt += 1
                else:
                    fail_cnt += 1
                    fk = (tag, f"FAIL_{bad[0]}_m{bad[1][2]}_w{len(bad[2])}/{bad[3]}")
                    fail_kinds[fk] += 1
                    if first_fail is None:
                        first_fail = (fk, p, bad)

        # Expand BFS
        kids = []
        if c in ("del", "successor"):
            kids = [(rows[:-1], steps[:-1])]
        elif c == "M":
            nxt2, _ = tp.M_step(p)
            kids = [nxt2]
        elif c == "limit":
            kids = [tp.E_step(p, 1), tp.E_step(p, 2)]
        for j in range(3, len(rows)):
            kids.append((rows[:j], steps[:j]))
        for nxt2 in kids:
            if len(nxt2[0]) <= max_len and nxt2 not in seen:
                seen.add(nxt2)
                q.append(nxt2)

    print(f"  [{mode:20s}] {name:13s}: checked={checked:4d}, ok={ok_cnt:4d}, fail={fail_cnt:4d}")
    if fail_cnt > 0:
        top3 = fail_kinds.most_common(3)
        print(f"      top fails: {top3}")
        fk, p, bad = first_fail
        print(f"      1st fail {fk}: bad={bad}")
        print(f"      P[3..]: {tp.show((p[0][2:], p[1][2:]))}")

if __name__ == "__main__":
    for mode in ("targets_0", "targets_inc", "targets_tail"):
        print(f"\n=== MODE: {mode} ===")
        for name, start, ml, bud in TARGETS:
            eval_rule(mode, name, start, ml, bud)
