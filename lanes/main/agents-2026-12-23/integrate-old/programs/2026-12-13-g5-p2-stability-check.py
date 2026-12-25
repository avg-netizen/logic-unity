#!/usr/bin/env python3
"""
G5: Test the round-5 width-uniform stability rule (from processed/2026-12-13-twopair-stability-probe.py)
on the first calls of P2 and Q, and diagnose any failure or needed condition.
"""

import importlib.util
from collections import Counter

spec = importlib.util.spec_from_file_location(
    "tp", "/srv/vault/_Inbox/gemini/logic-unity/processed/2026-12-13-twopair-stability-probe.py"
)
tp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tp)

BASE_R = ((0, 1, 2), (0, 1, 2, 3))
BASE_S = (1, 1)

P2 = (BASE_R + ((0, 1, 2, 3, 4), (2, 4, 5)), BASE_S + (2, 1))
Q = (BASE_R + ((0, 1, 2, 3, 4), (0, 1, 4, 5)), BASE_S + (2, 1))

def required_round5(rows, steps):
    """Exact round-5 uniform rule from processed/2026-12-13-twopair-stability-probe.py."""
    return tp.required_uniform(rows, steps)

def required_extended(rows, steps):
    """
    Purely uniform rule including base rows k=1, 2 and a >= 0:
      For EVERY row k in 1..len(rows), s/l with M = len(s) - l - 2, a = s[M], b = s[M+1]:
        - (a, k, M)
        - (b, k, M) if b < k
        - (u, k, max(0, M-1)) for u in s[M+2 : -2]
      In particular:
        k=1: (0,1,2)/1   -> M=0, a=0, b=1 -> (0, 1, 0)
        k=2: (0,1,2,3)/1 -> M=1, a=1, b=2 -> (1, 2, 1)
        k=3: (0,1,2,3,4)/2 -> M=1, a=1, b=2 -> (1, 3, 1), (2, 3, 1)
    """
    out = []
    for k in range(1, len(rows) + 1):
        s, l = rows[k - 1], steps[k - 1]
        M = len(s) - l - 2
        if M < 0:
            continue
        a = s[M]
        b = s[M + 1]
        out.append((a, k, M))
        if b < k:
            out.append((b, k, M))
        for u in s[M + 2 : -2]:
            out.append((u, k, max(0, M - 1)))
    return out

def check_path(name, start_p, req_fn, label, max_calls=25):
    p = start_p
    print(f"\n=== {name} [{label}] (up to {max_calls} calls) ===")
    ok_calls = 0
    for step_idx in range(1, max_calls + 1):
        rows, steps = p
        c = tp.raw_case(p)
        k = len(rows)
        t, l = rows[-1], steps[-1]
        if c == "zero":
            print(f"  call {step_idx}: reached zero after {ok_calls} ok calls.")
            break
        if c in ("del", "successor"):
            p = (rows[:-1], steps[:-1])
            ok_calls += 1
            continue
        if c == "limit":
            print(f"  call {step_idx}: hit limit unexpectedly.")
            break
        # M-step
        nxt, added = tp.M_step(p)
        M = len(t) - l - 2
        a0, n, src0 = t[M], M, t[M]
        req_p = req_fn(rows, steps)
        qrows, qsteps = nxt
        req_q = req_fn(qrows, qsteps)
        D = max([4, n + 2] + [m + 1 for _, _, m in req_p] + [m + 1 for _, _, m in req_q])
        cl = tp.closure(D, req_p)
        if (a0, k) not in cl[n]:
            print(f"  FIRST FAIL at call {step_idx}: anchor_missing (a0={a0}, k={k}, n={n}) on last={t}/{l}")
            print(f"    P[1..]: {tp.show(p)}")
            print(f"    req(P): {req_p}")
            return
        def term(u):
            if u < a0:
                return ("X", u)
            if u < k:
                return ("R", u)
            return ("O", src0 + (u - k))
        bad = []
        for u, v, m in req_q:
            (tu, u0), (tv, v0) = term(u), term(v)
            if tu == "R" and tv == "O":
                ok = m < n and (u0, k) in cl[m] and (v0 == a0 or (a0, v0) in cl[m])
            else:
                ok = (u0, v0) in cl[m]
            if not ok:
                bad.append((f"{tu}->{tv}", (u, v, m), (u0, v0), qrows[v - 1], qsteps[v - 1]))
        if bad:
            print(f"  FIRST FAIL at call {step_idx} on last={t}/{l} (a0={a0}, n={n}, added={added}):")
            print(f"    P[1..]: {tp.show(p)}")
            print(f"    Q[1..]: {tp.show(nxt)}")
            for item in bad[:5]:
                print(f"    missing: {item}")
            return
        ok_calls += 1
        p = nxt
    print(f"  ALL {ok_calls} calls derived cleanly! (current len={len(p[0])})")

if __name__ == "__main__":
    check_path("P2", P2, required_round5, "round5_uniform", max_calls=100)
    check_path("P2", P2, required_extended, "uniform_from_k1", max_calls=100)
    check_path("Q", Q, required_round5, "round5_uniform", max_calls=100)
    check_path("Q", Q, required_extended, "uniform_from_k1", max_calls=7000)
