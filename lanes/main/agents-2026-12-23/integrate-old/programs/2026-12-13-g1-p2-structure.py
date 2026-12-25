#!/usr/bin/env python3
"""
G1(b): Structural inspection of P2's path (calls 0..25) and exact block recurrence.
Reuses our TeX-derived engine from 2026-12-13-g1-p2-and-seated-roots.py.
"""

import importlib.util
from collections import Counter

spec = importlib.util.spec_from_file_location(
    "g1", "/srv/vault/_Inbox/gemini/logic-unity/2026-12-13-g1-p2-and-seated-roots.py"
)
g1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g1)

def fmt_row(r, l):
    return "(" + ",".join(map(str, r)) + ")/" + str(l)

def trace_P2_structure(steps_to_show=20, max_calls=2000):
    rows, steps = list(g1.P2_R), list(g1.P2_S)
    print("=== FIRST 20 CALLS OF P2 ===")
    print(f"call  0 (len={len(rows):2d}): " + " ".join(fmt_row(r, l) for r, l in zip(rows, steps)))

    exact_forms = Counter()
    call_types = Counter()
    for step_idx in range(1, max_calls + 1):
        c = g1.rank_case_tex(rows, steps)
        t, l = rows[-1], steps[-1]
        n = len(rows)
        sr_set = set(g1.seated_roots(rows, steps)) if step_idx <= 40 else set()
        if c == "M":
            if len(t) == 5:
                call_types["M_seated_root"] += 1
            elif len(t) == 3:
                call_types["M_w3"] += 1
            elif len(t) == 4:
                if t[0] == 0 and t[1] == 1:
                    call_types["M_w4_base01"] += 1
                else:
                    call_types["M_w4_other"] += 1
        else:
            call_types[c] += 1

        # Perform step
        if c in ("del", "successor"):
            rows.pop()
            steps.pop()
            appended = []
        else:
            a = t[-l - 2]
            b = t[-l - 1] - 1
            rows.pop()
            steps.pop()
            t_head = t[0]
            t_m2 = t[-2]
            appended = []
            for idx in range(a - 1, b):
                s = rows[idx]
                mapped = tuple(
                    x if x < t_head else (t[t.index(x) + l] if x < a else t_m2 + x - a)
                    for x in s
                )
                rows.append(mapped)
                steps.append(steps[idx])
                appended.append((mapped, steps[idx]))

        if step_idx <= steps_to_show:
            act = f"{c} on {fmt_row(t, l)}"
            if len(rows) <= 25:
                body = " ".join(fmt_row(r, ll) for r, ll in zip(rows, steps))
            else:
                body = f"... (len={len(rows)}, appended {len(appended)} rows: " + " ".join(fmt_row(r, ll) for r, ll in appended[:6]) + (" ...)" if len(appended) > 6 else ")")
            print(f"call {step_idx:2d} [{act:22s}] -> len={len(rows):3d} (+{len(appended):2d}): {body}")

        # Classify every appended row by exact syntactic template (for all calls <= 500)
        if step_idx <= 500:
            for idx_offset, (r, ll) in enumerate(appended):
                k = len(rows) - len(appended) + idx_offset + 1
                if len(r) == 3 and ll == 1:
                    if r[0] == k - 1:
                        exact_forms["w3_adjacent (k-1,k,k+1)/1"] += 1
                    else:
                        exact_forms["w3_jump (x,k,k+1)/1 (x<k-1)"] += 1
                elif len(r) == 4 and ll == 1:
                    if r[0] == 0 and r[1] == 1:
                        exact_forms["w4_base01 (0,1,k,k+1)/1"] += 1
                    elif r[1] == k - 1:
                        exact_forms["w4_seat_mid (a,k-1,k,k+1)/1"] += 1
                    else:
                        exact_forms["w4_other (x,y,k,k+1)/1"] += 1
                elif len(r) == 5 and ll == 2:
                    if r[1:] == (k - 2, k - 1, k, k + 1):
                        exact_forms["w5_seated_root (a,k-2,k-1,k,k+1)/2"] += 1
                    else:
                        exact_forms["w5_other"] += 1
                else:
                    exact_forms[f"OTHER_{len(r)}/{ll}"] += 1

    print(f"\n=== CALL TYPES IN FIRST {max_calls} CALLS ===")
    for k, v in sorted(call_types.items()):
        print(f"  {k}: {v}")
    print(f"\n=== APPENDED ROW TEMPLATES IN FIRST 500 CALLS ===")
    for k, v in sorted(exact_forms.items()):
        print(f"  {k}: {v}")

if __name__ == "__main__":
    trace_P2_structure(steps_to_show=16, max_calls=2000)
