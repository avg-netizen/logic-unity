## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# WITNESSES (F): Pre-Cut Ceiling, Quantitative `Triple`-Lift, and Window Lift Obstruction at and below `FirstFork`

- **Date**: 2026-12-23 (started 20:18 CST)
- **Target**: WITNESSES (F) (`BLOCKED-OPUS56.md` #2/#8; `ROADMAP.md` Active Target 2 — `RealizeCompletion.Raised`, `Window q d n (d - 1)` for `4 * d ≤ n`, A-R2457)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2018-gemini-witness-forward-firstfork.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFirstFork.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork`)
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFirstFork.lean` — exit code 0, zero warnings, zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`.

---

## 1. Executive Summary & Honest Scope Assessment

**Does this settle WITNESSES (F)?** **No.** Full `Window q d n (d - 1)` for `4 * d ≤ n` (and therefore `∀ q n, Range q d n → Every H q d n` and `DyadicTests.Universal H`) remains **open**.

**What this work proves (all `Lean-checked`)**: Building on `LogicUnity.CrossRepo.GeminiWitnessForwardBand`, `RealizeCompletionRaisedPersistent`, and `RealizeTapePointwiseOriginGrowth`, we sharpen the `FirstFork` / `Window` competition in four ways — including a **structural obstruction** proving that the existing `Range.early` / `Range.before_any` lifting mechanism from the seed (or from any `Slice` below `FirstFork`) **cannot** clear any dyadic window `(2^(q+n-1), 2^(q+n)]` with `4 * d ≤ n`:

1. **Strict Pre-Cut Ceiling Below `FirstFork` (`PreCutAnatomy`)**: For **every** `Slice q d z x` (good or bad) with `2^(q+2*d) ≤ z < min z₀ (2^(q+8*d))` and `4 * d ≤ q`, its pre-cut image satisfies `actN (z + 1) (shiftWord (x - 1)) (2^(q + d) - 1) < 2^(q + 2*d)`. Conversely, any `Slice` below `2^(q+8*d)` whose pre-cut reaches `2^(q+2*d)` forces `Triple (2^(q+d)) (2^(q+2*d)) z` and `2^(q+4*d) ≤ z`. At `z₀ < 2^(q+8*d)`, **any** cut-crossing `Slice q d z₀ x` (good or bad) is automatically `Low`, hits `2^(q+2*d)` exactly at some `b ∈ (2^(q+1), 2^(q+d))`, and has bit `2^(q+2*d)` equal to `0`; if `x` is good (`Base q d (d - 1) x`), `b` lies strictly in the last dyadic half `(2^(q+(d-1)), 2^(q+d))`.
2. **Quantitative `Triple`-Lift (`TripleLift`)**: Strengthening `Range.before_any` (which only asserted `∃ N, ∀ p > N`), for **any** `Slice q d z x` (`2^(q+2*d) ≤ z < p`) with pre-cut `r`, the explicit condition `Triple r z p` produces a `Low` row `(t, y)` with `z < t ≤ p` and `Same q d x y` (`∀ j < d, Base q d j x ↔ Base q d j y`). Thus tight `Slice`s lift to tight `Low` rows beating all rows at height `≤ z`, while `BreakAt q d i` rows lift to higher `BreakAt q d i` `Low` rows. For the shifted seed `move (2^(q+2*d)) z (seed q d)`, the pre-cut is height-independent and equals `seedPreCut q d ∈ (2^(q+d+(d-1)), 2^(q+2*d))`.
3. **Window Lift Obstruction via `Triple.far` (`WindowLiftObstruction`)**: Any `Triple r z (2^k)` with `0 < r`, `1 ≤ k`, and `2^(k-1) < z < 2^k` unconditionally forces `z < 2 * r` (and `2^(k-2) < r` for `2 ≤ k`). Consequently:
   - `¬ Triple (seedPreCut q d) z (2^(q+n))` for every `z ∈ (2^(q+n-1), 2^(q+n))` whenever `2*d + 2 ≤ n` (in particular, all `4*d ≤ n`).
   - `¬ Triple r z (2^(q+n))` for every `Slice q d z x` below `FirstFork` in `(2^(q+n-1), min z₀ (2^(q+n)))` (`4*d ≤ q`, `4*d ≤ n < 8*d`).
   - At `FirstFork q d z₀ ∈ (2^(q+n-1), 2^(q+n))`, lifting a tight `Slice q d z₀ y` above `z₀` inside the window via `Triple r z₀ (2^(q+n))` **requires** `z₀ < 2 * r`, **forces** `Low q d z₀ y` (so no shifted good row from below `z₀` can be lifted), **forces** an exact cut hit in `(2^(q+(d-1)), 2^(q+d))`, and **forces** bit `2^(q+2*d)` of `y` to be `0`.
4. **Top-of-Window `FirstFork` Collapse (`FirstForkBoundary`)**: When `z₀ = 2^(q+n)` (`4*d ≤ n < 8*d`, `4*d ≤ q`), `Window q d n i` is equivalent to pure same-height competition at `z₀`: every bad `Slice` at `z₀` must be beaten by a smaller good `Low` row at `z₀`.

**Plain statement of limitations**:
- Every theorem is conditional on `H : Leveled` and restricted to the `Raised` family (`RealizeCompletion.Raised`).
- All `FirstFork` band results require `4 * d ≤ q` and `z₀ < 2^(q + 8 * d)` (matching `GeminiWitnessForwardBand`).
- The obstruction (`seed_lift_blocked_in_window`, `below_firstFork_lift_blocked_in_window`, `good_at_firstFork_lift_requires_low_and_cut`) rules out the `Triple r z (2^(q+n))` single-step lifting route from `seed q d` or from heights `< z₀`; it does **not** rule out good `Low` rows arising by other mechanisms (e.g., genuinely new cut-crossing good `Low` rows at `z₀` or above `z₀`).

---

## 2. Graded Claim Inventory

| Theorem (`LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.*`) | Grade | Statement Summary |
|---|---|---|
| `cut_crossing_forces_triple` | **Lean-checked** | Any `Slice q d z x` (`2^(q+2*d) ≤ z < 2^(q+8*d)`, `4*d ≤ q`) with pre-cut `≥ 2^(q+2*d)` forces `Triple (2^(q+d)) (2^(q+2*d)) z ∧ 2^(q+4*d) ≤ z`. |
| `precut_lt_cut_below_firstFork` | **Lean-checked** | Every `Slice q d z x` (good or bad) with `2^(q+2*d) ≤ z < min z₀ (2^(q+8*d))` (`4*d ≤ q`) has pre-cut `< 2^(q+2*d)`. |
| `cut_crossing_at_firstFork_is_low` | **Lean-checked** | Any `Slice q d z₀ x` at `FirstFork q d z₀ < 2^(q+8*d)` (`4*d ≤ q`) with pre-cut `≥ 2^(q+2*d)` is `Low`, hits `2^(q+2*d)` exactly in `(2^(q+1), 2^(q+d))`, and has bit `2^(q+2*d)` equal to `0`. |
| `good_cut_crossing_hits_last_half` | **Lean-checked** | If `x` in `cut_crossing_at_firstFork_is_low` is good (`Base q d (d - 1) x`), the exact cut-hitting input `b` satisfies `2^(q+(d-1)) < b < 2^(q+d)`. |
| `slice_lift_of_triple` | **Lean-checked** | Quantitative `Range.before_any`: `Triple r z p` (`2^(q+2*d) ≤ z < p`) lifts any `Slice q d z x` to `y` with `Slice q d p y ∧ y + 2^z < 2^p ∧ Same q d x y`. |
| `slice_lift_low_of_triple` | **Lean-checked** | Retracts `slice_lift_of_triple` to a `Low` row `(t, y)` with `z < t ≤ p` and `Same q d x y`. |
| `good_lift_beats_all_le` | **Lean-checked** | Lifting a tight `Slice` via `Triple r z p` produces a tight `Low` row in `(z, p]` strictly beating every row at height `≤ z`. |
| `bad_lift_spawns_higher_bad` | **Lean-checked** | Lifting a `BreakAt q d i` `Slice` via `Triple r z p` spawns a `Low` row in `(z, p]` with the same `BreakAt q d i`. |
| `seedPreCut_bounds` | **Lean-checked** | `2^(q + d + (d - 1)) < seedPreCut q d < 2^(q + 2*d)`. |
| `move_seed_preCut` | **Lean-checked** | `actN (z + 1) (shiftWord (move (2^(q+2*d)) z (seed q d) - 1)) (2^(q+d) - 1) = seedPreCut q d` for all `z ≥ 2^(q+2*d)`. |
| `seed_lift_low_of_triple` | **Lean-checked** | `Triple (seedPreCut q d) z p` (`2^(q+2*d) ≤ z < p`) produces a tight `Low` row in `(z, p]`. |
| `window_triple_forces_half` | **Lean-checked** | `0 < r`, `1 ≤ k`, `2^(k-1) < z < 2^k`, `Triple r z (2^k)` implies `z < 2 * r`. |
| `window_triple_forces_quarter` | **Lean-checked** | Under the same hypotheses (`2 ≤ k`), `2^(k-2) < r`. |
| `seed_lift_blocked_in_window` | **Lean-checked** | For `2*d + 2 ≤ n` and `2^(q+n-1) < z < 2^(q+n)`, `¬ Triple (seedPreCut q d) z (2^(q+n))`. |
| `below_firstFork_lift_blocked_in_window` | **Lean-checked** | For `4*d ≤ q`, `4*d ≤ n < 8*d`, and any `Slice q d z x` with `2^(q+n-1) < z < min z₀ (2^(q+n))`, `¬ Triple r z (2^(q+n))`. |
| `good_at_firstFork_lift_requires_low_and_cut` | **Lean-checked** | At `z₀ ∈ (2^(q+n-1), 2^(q+n))` (`4*d ≤ q`, `4*d ≤ n < 8*d`), a tight `Slice q d z₀ y` satisfies `Triple r z₀ (2^(q+n))` only if `z₀ < 2 * r`, `Low q d z₀ y`, exact cut hit in `(2^(q+(d-1)), 2^(q+d))`, and bit `2^(q+2*d)` equal to `0`. |
| `window_at_firstFork_top_iff` | **Lean-checked** | When `z₀ = 2^(q+n)` (`4*d ≤ q`, `4*d ≤ n < 8*d`), `Window q d n i` is equivalent to same-height competition at `z₀`. |

---

## 3. Refuted Conjectures & Computational Checks (For Future Reference)

During exploration we tested two candidate shortcuts computationally on finite Laver tables ($A_8$–$A_{13}$) and ruled both out:

1. **Non-image bit conjecture (refuted, finite counterexample)**: "`k ∉ range(actN N w)` forces bit `k` of `evalL N w - 1` to be `1`." **False**: in $A_8$, `a = 1` has `range(actN) = {1, 2, 4, 8}`, yet bits `3, 5, 6, 7` of `a - 1 = 0` are all `0`.
2. **Lower-half pre-cut floor conjecture (refuted, small-$z$ artifact)**: For `0 < a < 2^(z-1)` with `value (2^(z+1)) a (2^b) = 2^z`, letting `r = v_2(value (2^(z+1)) a (2^(b-1)))`, exhaustive computation in $A_{13}$ gave `min_r(z) = max(z - 2^(v_2(z)), ⌊z/2⌋)` for every `2 ≤ z ≤ 12` (so `2^k < z → 2^k ≤ r` held with 0 failures for `z ≤ 12`). **However**, this is a small-`z` artifact below the Laver-table threshold `q_5`: at `z = q_5 - 1` (`> 2^512`), `a = 1 < 2^(z-1)` hits `2^z` at `b = 4` (`2^4 = 16`) with `r = 8 ≪ z / 2`. Therefore, one **cannot** prove `¬ Record q d z` below `FirstFork` from a generic lower-half pre-cut floor alone.

---

## 4. Next Steps for WITNESSES (F)

The remaining bottleneck at the first fork window (`2^(q+n-1) < z₀ ≤ 2^(q+n)`, `4*d ≤ n < 8*d`) is now sharply localized:
1. **Existence/absence of a cut-crossing good `Low` row at `z₀`**: Either construct a good `Low` row `y` at `z₀` (which by `good_at_firstFork_lift_requires_low_and_cut` and `good_cut_crossing_hits_last_half` must hit `2^(q+2*d)` in `(2^(q+(d-1)), 2^(q+d))`, have bit `2^(q+2*d)` equal to `0`, and—to lift above `z₀` in the window—satisfy `z₀ < 2 * r(y)`), **or** show that no such good `Low` row beats a bad `Low` row at `z₀` (especially in the boundary case `z₀ = 2^(q+n)` where `window_at_firstFork_top_iff` reduces `Window` to `y < x` at `z₀` alone).
2. **Comparing `r_bad` vs `r_good` at `z₀`**: Every bad `Slice` at `z₀` is `Low` and hits `2^(q+2*d)` in `(2^(q+1), 2^(q+d))`; if a bad `Low` row at `z₀` has `z₀ < 2 * r_bad` and `Triple r_bad z₀ (2^(q+n))`, then `bad_lift_spawns_higher_bad` pushes the bad `BreakAt` pattern strictly above `z₀` into `(z₀, 2^(q+n)]`.

---

## 5. Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardFirstFork.lean
```

Output:
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.cut_crossing_forces_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.precut_lt_cut_below_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.cut_crossing_at_firstFork_is_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_cut_crossing_hits_last_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.slice_lift_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.slice_lift_low_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_lift_beats_all_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.bad_lift_spawns_higher_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seedPreCut_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.move_seed_preCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seed_lift_low_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_triple_forces_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_triple_forces_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.seed_lift_blocked_in_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.below_firstFork_lift_blocked_in_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.good_at_firstFork_lift_requires_low_and_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardFirstFork.window_at_firstFork_top_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
