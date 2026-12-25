#!/usr/bin/env python3
"""
G6(a): Deep adversarial stress-test of (6,2) terminals below initChild.

Implemented from scratch using our TeX-derived raw BLP engine
(processed/2026-12-13-g1-p2-and-seated-roots.py), NOT blp.py or i1_init_six_two.py.

Tests on varied walks (m in {1, 2, 3}, both random walks and completion-seeking
adversarial walks, up to length 800):
  (i)   head >= 3?
  (ii)  copies exactly 1 row?
  (iii) never blocked (no .del)?
  (iv)  exact completion shapes when completion is nonempty, including:
        - whether the copied row is suitable (length odd >= 5)
        - exact chain length |T|
        - whether the external predecessor edge (source of the inserted row(s)
          in the completion chain) is present and where it lies relative to the
          head/anchor/copied row!
"""

import importlib.util
import random
from collections import Counter

spec = importlib.util.spec_from_file_location(
    "g1", "/srv/vault/_Inbox/gemini/logic-unity/processed/2026-12-13-g1-p2-and-seated-roots.py"
)
g1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g1)

def E_tex(rows, steps, m):
    """Exact p.E(m) from Qi's TeX def:operation_E."""
    a = rows[-1][-3]
    r, s = list(rows[:-1]), list(steps[:-1])
    for _ in range(m):
        n1 = len(r)
        r.append((a, n1 + 1, n1 + 2))
        s.append(1)
        cp = g1.copied_tex(r, s)
        assert cp is not None
        r, s = cp
    return r, s

# Named.init and its first M child (initChild) directly from Qi's TeX / A-R966
INIT_R = [
    (0, 1, 2),
    (0, 1, 2, 3),
    (0, 1, 2, 3, 4),
    (0, 1, 2, 3, 4, 5),
    (0, 1, 2, 3, 5, 6),
    (0, 1, 2, 3, 5, 6, 7),
    (0, 1, 2, 3, 5, 6, 7, 8),
]
INIT_S = [1, 1, 2, 2, 3, 3, 3]

INIT_CHILD_R = [
    (0, 1, 2),
    (0, 1, 2, 3),
    (0, 1, 2, 3, 4),
    (0, 1, 2, 3, 4, 5),
    (0, 1, 2, 3, 5, 6),
    (0, 1, 2, 3, 5, 6, 7),
    (3, 5, 6, 7, 8),
    (3, 5, 6, 7, 8, 9),
]
INIT_CHILD_S = [1, 1, 2, 2, 3, 3, 2, 2]

assert g1.is_valid_blp(INIT_R, INIT_S), "INIT invalid"
assert g1.is_valid_blp(INIT_CHILD_R, INIT_CHILD_S), "INIT_CHILD invalid"
mc, _ = g1.M_tex(INIT_R, INIT_S)
assert mc == (INIT_CHILD_R, INIT_CHILD_S), f"M(INIT) mismatch: {mc}"

def analyze_six_two(rows, steps):
    """Inspect a terminal (6,2) row s = (x0, x1, lo, hi, n, n+1)/2 at address n."""
    n = len(rows)
    s, l = rows[-1], steps[-1]
    assert len(s) == 6 and l == 2
    x0, x1, lo, hi, k, k1 = s
    assert k == n and k1 == n + 1
    head_ok = (x0 >= 3)
    copy_count = hi - lo
    cp = g1.copied_tex(rows, steps)
    if cp is None:
        return {
            "blocked": True,
            "head_ok": head_ok,
            "copy_count": copy_count,
            "x0": x0, "x1": x1, "lo": lo, "hi": hi, "n": n,
        }
    (mr, ms), added = g1.M_tex(rows, steps)
    cp_r, cp_s = cp
    # Inspect the copied row(s)
    copied_rows = [(cp_r[idx], cp_s[idx]) for idx in range(n - 1, len(cp_r))]
    src_rows = [(rows[idx], steps[idx]) for idx in range(lo - 1, hi - 1)]

    # If completion happened, inspect the exact completion chain(s)
    comp_details = []
    if added > 0:
        for idx in range(n - 1, len(cp_r)):
            sr_row, sr_step = cp_r[idx], cp_s[idx]
            if g1.is_suitable(sr_row):
                # Recompute exact T chain
                x = sr_row[sr_step]
                stop = sr_row[sr_step - 1]
                chain = [x]
                while x > stop:
                    x = cp_r[x - 1][-3]
                    chain.append(x)
                T = chain[1:-1]
                # Check where T elements lie relative to x0, x1, lo, hi, n
                # and whether the final element chain[-1] == stop (exact match) or < stop (overshoot!)
                overshoot = (chain[-1] < stop)
                # Also check if any element of T lies in (x0, x1), (x1, lo), etc.
                t_zones = []
                for t_val in T:
                    if t_val < x0:
                        t_zones.append("<x0")
                    elif t_val == x0:
                        t_zones.append("=x0")
                    elif t_val < x1:
                        t_zones.append("(x0,x1)")
                    elif t_val == x1:
                        t_zones.append("=x1")
                    elif t_val < lo:
                        t_zones.append("(x1,lo)")
                    elif t_val == lo:
                        t_zones.append("=lo")
                    else:
                        t_zones.append(">lo")
                comp_details.append({
                    "copied_shape": (len(sr_row), sr_step),
                    "gap": (stop, sr_row[sr_step]),
                    "T_len": len(T),
                    "overshoot": overshoot,
                    "chain_end_rel": "exact" if chain[-1] == stop else f"under({chain[-1]}<{stop})",
                    "t_zones": tuple(t_zones),
                    "new_shapes": tuple((len(mr[j]), ms[j]) for j in range(idx, idx + len(T) + 1)),
                })

    return {
        "blocked": False,
        "head_ok": head_ok,
        "copy_count": copy_count,
        "added": added,
        "src_shapes": tuple((len(r), st) for r, st in src_rows),
        "comp_details": comp_details,
        "x0": x0, "x1": x1, "lo": lo, "hi": hi, "n": n,
        "s": s,
    }

def run_stress_test():
    rng = random.Random(20261213)
    stats = Counter()
    comp_shapes = Counter()
    src_shape_stats = Counter()
    overshoot_witnesses = []
    anomaly_witnesses = []
    long_comp_witnesses = []
    total_six_two = 0
    total_steps = 0

    # Strategy 1: 200 diverse random walks (m in {1, 2, 3}, max_len=600, up to 2000 steps)
    # Strategy 2: 100 prefix-cut + E(m) walks (sampling Under initChild, not just raw descendants!)
    for mode in ("raw_walks", "under_walks"):
        n_trials = 200 if mode == "raw_walks" else 100
        for trial in range(n_trials):
            rows, steps = list(INIT_CHILD_R), list(INIT_CHILD_S)
            for step in range(2000):
                total_steps += 1
                c = g1.rank_case_tex(rows, steps)
                if c == "zero":
                    break
                s, l = rows[-1], steps[-1]
                if len(s) == 6 and l == 2:
                    total_six_two += 1
                    info = analyze_six_two(rows, steps)
                    key = (
                        mode,
                        "blocked" if info["blocked"] else "ok",
                        "head>=3" if info["head_ok"] else f"head={info['x0']}",
                        f"copies={info['copy_count']}",
                        f"added={info.get('added', -1)}",
                    )
                    stats[key] += 1
                    if not info["blocked"]:
                        src_shape_stats[(info["src_shapes"], info["added"] > 0)] += 1
                        if not info["head_ok"] or info["copy_count"] != 1:
                            if len(anomaly_witnesses) < 5:
                                anomaly_witnesses.append((mode, trial, step, info, list(zip(rows, steps))[-8:]))
                        for cd in info["comp_details"]:
                            comp_shapes[(cd["copied_shape"], cd["T_len"], cd["overshoot"], cd["t_zones"], cd["new_shapes"])] += 1
                            if cd["overshoot"] and len(overshoot_witnesses) < 5:
                                overshoot_witnesses.append((mode, trial, step, info, cd, list(zip(rows, steps))))
                            if cd["T_len"] >= 2 and len(long_comp_witnesses) < 5:
                                long_comp_witnesses.append((mode, trial, step, info, cd, list(zip(rows, steps))[-10:]))
                    else:
                        if len(anomaly_witnesses) < 5:
                            anomaly_witnesses.append((mode, trial, step, info, list(zip(rows, steps))[-8:]))

                # Take next step
                if mode == "under_walks" and len(rows) > 4 and rng.random() < 0.08:
                    # Occasional prefix cut to probe Under(initChild)
                    cut = rng.randint(3, len(rows) - 1)
                    rows, steps = rows[:cut], steps[:cut]
                    continue

                if c == "limit":
                    m = rng.choice([1, 1, 2, 2, 3])
                    rows, steps = E_tex(rows, steps, m)
                elif c == "M":
                    (rows, steps), _ = g1.M_tex(rows, steps)
                else:
                    rows, steps = rows[:-1], steps[:-1]

                if len(rows) > 600:
                    break

    print(f"=== G6(a) ADVERSARIAL STRESS-TEST OF (6,2) TERMINALS BELOW initChild ===")
    print(f"Total steps walked: {total_steps}")
    print(f"Total (6,2) terminals inspected: {total_six_two}")
    print("\n--- Summary by (mode, status, head, copy_count, added) ---")
    for k, v in sorted(stats.items()):
        print(f"  {v:6d}  {k}")

    print("\n--- Source row shapes copied by (6,2) terminals ---")
    for k, v in src_shape_stats.most_common(20):
        print(f"  {v:6d}  src={k[0]}  completes={k[1]}")

    print("\n--- Exact completion shapes (copied_shape, T_len, overshoot, t_zones, new_shapes) ---")
    for k, v in comp_shapes.most_common(25):
        print(f"  {v:6d}  {k}")

    print(f"\n--- Anomalies (blocked / head<3 / copy_count!=1): {len(anomaly_witnesses)} ---")
    for w in anomaly_witnesses:
        print("  ANOMALY:", w[:4])
        print("    tail:", w[4])

    print(f"\n--- Predecessor Overshoot Witnesses (chain_end < stop): {len(overshoot_witnesses)} ---")
    for mode, trial, step, info, cd, pat in overshoot_witnesses[:3]:
        print(f"  OVERSHOOT [{mode} t={trial} s={step}] len={len(pat)} last={info['s']}/2")
        print(f"    cd={cd}")
        if len(pat) <= 25:
            for idx, (r, st) in enumerate(pat, 1):
                print(f"      {idx:2d}: {r}/{st}")
        else:
            print(f"    rows around lo={info['lo']}..n={info['n']}:")
            for idx in range(max(1, info['x0'] - 2), len(pat) + 1):
                r, st = pat[idx - 1]
                print(f"      {idx:2d}: {r}/{st}")

    print(f"\n--- Long Completion Witnesses (|T| >= 2): {len(long_comp_witnesses)} ---")
    for mode, trial, step, info, cd, tail in long_comp_witnesses[:3]:
        print(f"  LONG COMP [{mode} t={trial} s={step}] last={info['s']}/2, cd={cd}")
        print(f"    tail: {tail}")

if __name__ == "__main__":
    run_stress_test()
