# WITNESSES (F): Completion of `GeminiWitnessForwardSplitBound` (`SplitRowBounds`, `DyadicSuffixTriple`, `FirstBreakHierarchy`)

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1528-gemini-witness-forward-split-bound-complete.md`
- **Target**: WITNESSES (F) (`ROADMAP.md` Active 3; `BLOCKED-OPUS56.md` Rows 2, 8, 27), specifically completing the three unfinished theorem groups documented in `GeminiWitnessForwardSplitBound.lean` and flagged as unproved in `N:check-witness-forward` §1.1 and `OPEN-TARGETS.md` §2.
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardSplitBoundComplete.lean` (module `LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete`)
- **Build status**: Compiles cleanly against the unmodified repo via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardSplitBoundComplete.lean` with exit 0, zero warnings, zero `sorry`, zero `native_decide`.

---

## 1. Honest Scope & Limitations

- **Grade**: All 18 public theorems in `GeminiWitnessForwardSplitBoundComplete.lean` are **Lean-checked** (`[propext, Classical.choice, Quot.sound]` only).
- **What this settles**: This resolves the exact backlog gap flagged in `N:check-witness-forward` §1.1—where `GeminiWitnessForwardSplitBound.lean` in the repo had only 4 private helpers, `seedPreCut`, and `seedPreCut_bounds_sb` while its header claimed three major theorem groups—by proving all three groups completely and cleanly on top of `GeminiWitnessForwardFirstFork` and `GeminiWitnessForwardWindow`.
- **What this does NOT settle (plainly stated)**:
  1. Every result depending on `H : Leveled` is **conditional on `Leveled`** (matching the `Raised` family framework in `RealizeCompletionRaised*`, `GeminiWitnessForwardBand`, `GeminiWitnessForwardFirstFork`, and `GeminiWitnessForwardWindow`). Only `dot_residue_gt_jump`, `dot_residue_eq_of_le`, `dot_floor_seed_residue_eq`, `split_dot_retract_gt_jump`, `firstFork_le_firstBreak`, and `firstBreak_dyadic_suffix_le` are `Leveled`-free.
  2. All results concern the `Raised` family (`Window q d n (d - 1)` for `4 * d ≤ n < 8 * d`) and do **not** settle WITNESSES (F) in full generality or close `Window q d n (d - 1)` across the `4 * d ≤ n < 8 * d` band.
  3. In particular, `split_low_gt_floor_threshold` shows a **negative** result for one candidate refutation route: no bad `Low` row produced by `Range.split` can ever satisfy the `GeminiWitnessForwardWindow` §4 floor-separation refutation threshold `x < seed q d + 2^(2^(q + d + i) + 1)`.

---

## 2. Summary of Lean-Checked Results

### Group 1: Split-Row Residue & Universal Lower Bound (`SplitRowBounds`)

1. **`dot_residue_gt_jump`** *(Lean-checked, `Leveled`-free)*:
   For any `g, w : LTerm` and `r < z < p + 1` with `sigN (p + 1) g = r` and `actN (p + 1) g r = z`,
   `2^z - 2^r < PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w))`.
   Proof uses `AppMovingObserver.evalL_residue`, `RealizeRowSolver.residue_at_jump`, and `active_application_depth`.
2. **`dot_residue_eq_of_le`** and **`dot_floor_seed_residue_eq`** *(Lean-checked, `Leveled`-free)*:
   When `evalL (z + 1) w ≤ 2^r` (in particular when `evalL (z + 1) w = seed q d` and `2^(q + d) ≤ r`), `lower_half_run` gives the exact floor-block residue
   `PositiveResidue (2^(z + 1)) (evalL (p + 1) (.dot g w)) = 2^z - 2^r + evalL (z + 1) w`.
3. **`split_dot_retract_gt_jump`** *(Lean-checked, `Leveled`-free)* and **`split_low_gt_floor_threshold`** *(Lean-checked, conditional on `Leveled`)*:
   Every `Range.split` bad `Low` row `(t, x)` retracted from any height `z ≥ 2^(q + (d + d))` (via `Slice.retract` and `move_residue`) satisfies
   `2^z - 2^(2^(q + d + i)) < PositiveResidue (2^(z + 1)) x ≤ x`,
   and since `2^(q + d + i) + 2 ≤ 2 * 2^(q + d + i) ≤ z`, unconditionally exceeds the `GeminiWitnessForwardWindow` §4 threshold:
   `seed q d + 2^(2^(q + d + i) + 1) < x`.
   Hence `Range.split` rows can never trigger `refute_universal_of_low_top_lt`.
4. **`floor_good_lift_residue_lt_bad`** *(Lean-checked, conditional on `Leveled`)*:
   At the floor `z₀ = 2^(q + (d + d))`, both floor-lifted good words (with `sigN = seedPreCut q d`) and floor-lifted bad words (with `sigN = 2^(q + d + i)`, `i < d`) have exact floor-block residues `2^z₀ - 2^r + seed q d`, and because `2^(q + d + i) < seedPreCut q d`, the good-lift residue is strictly smaller than every bad-lift residue.

### Group 2: Dyadic-Suffix `Base` → `Triple` Extraction (`DyadicSuffixTriple`)

5. **`cut_crossing_base_forces_triple`** *(Lean-checked, conditional on `Leveled`)*:
   For any `m` with `2^m < d`, any `Slice q d z x` (`2^(q + 2*d) ≤ z < 2^(q + 8*d)`, `4 * d ≤ q`) satisfying `Base q d (d - 2^m) x` whose pre-cut crosses `2^(q + 2*d)` forces `Triple (2^(q + d + (d - 2^m))) (2^(q + 2*d)) z`.
   Proof builds `Returns (2^(q + d)) (2^(q + (d - 2^m)))` via `Scale.divides`, extracts a crossing `Triple` hitting `2^(q + 2*d)` exactly (ruling out strict overshoot by `sharp_price` against `z < 2^(q + 8*d)`), and rounds the first entry down via `back_interval` and `back_exp`.
6. **`good_cut_crossing_forces_top_break_triple`** *(Lean-checked, conditional on `Leveled`)*:
   `m = 0` corollary: any cut-crossing good `Slice q d z y` (`Base q d (d - 1) y`) below `2^(q + 8*d)` forces `Triple (2^(q + d + (d - 1))) (2^(q + 2*d)) z`.
7. **`good_cut_crossing_spawns_top_bad_low`** *(Lean-checked, conditional on `Leveled`)*:
   For `3 ≤ d`, `4 * d ≤ q`, `FirstFork q d z₀`, any cut-crossing good `Slice q d z y` below `2^(q + 8*d)` unconditionally spawns a bad `Low` row `(t, x)` with `z₀ ≤ t ≤ z` and `BreakAt q d (d - 1) x`.
8. **`good_cut_crossing_at_firstFork_spawns_bad`** and **`no_good_cut_crossing_at_firstFork_of_no_top_break`** *(Lean-checked, conditional on `Leveled`)*:
   At `z = z₀ < 2^(q + 8*d)`, any cut-crossing good `Slice` at `z₀` forces a `BreakAt q d (d - 1)` bad `Low` row at `z₀` itself; contrapositively, if `¬ Triple (2^(q + d + (d - 1))) (2^(q + 2*d)) z₀`, no good `Slice` at `z₀` crosses `2^(q + 2*d)`.
9. **`top_break_cut_crossing_forces_prev_triple`** *(Lean-checked, conditional on `Leveled`)*:
   `m = 1` corollary (`3 ≤ d`): any cut-crossing `BreakAt q d (d - 1)` `Slice` below `2^(q + 8*d)` forces `Triple (2^(q + d + (d - 2))) (2^(q + 2*d)) z`.

### Group 3: `FirstBreak` and `FirstSeedLift` Hierarchy (`FirstBreakHierarchy`)

10. **`exists_firstBreak`** and **`exists_firstSeedLift`** *(Lean-checked, conditional on `Leveled`)*:
    Existence and uniqueness of `FirstBreak q d i z_i` (`i < d`) and `FirstSeedLift q d z_s` via `triple_above` and `Nat.find`.
11. **`firstFork_le_firstBreak`** *(Lean-checked, `Leveled`-free)*, **`firstBreak_dyadic_suffix_le`** *(Lean-checked, `Leveled`-free)*, and **`firstBreak_top_le_firstSeedLift`** *(Lean-checked, conditional on `Leveled`)*:
    Monotone ordering `z₀ ≤ z_i` for all `i < d`, dyadic-suffix ordering `z_{d - 2^m} ≤ z_i` for all `2^m < d` and `d - 2^m ≤ i < d`, and `z_{d - 1} ≤ z_s`.
12. **`strict_separation_blocks_good_firstFork_lift`** *(Lean-checked, conditional on `Leveled`)*:
    If `z₀ < z_{d - 1}` and `z₀ ∈ (2^(q + n - 1), 2^(q + n))` (`4 * d ≤ n < 8 * d`, `4 * d ≤ q`), then every good `Slice q d z₀ y` stays strictly below `2^(q + 2*d)` at its pre-cut `2^(q + d) - 1` and cannot lift across the window via `Triple r z₀ (2^(q + n))`.

---

## 3. What Remains Open for WITNESSES (F)

1. Deciding `Window q d n (d - 1)` in the open band `4 * d ≤ n < 8 * d` (even under `Leveled` on the `Raised` family): specifically, determining whether a bad `Low` row at or above `FirstFork q d z₀` can outcompete all good `Low` rows (e.g., when `z₀ < z_{d-1}` blocks good lifts from `z₀`, whether a good row above `z₀` still exists or whether a bad row at `z₀` wins).
2. Unconditional (non-`Leveled`) witnesses / general `RowActs` bounds for `(F)` (`Force.short k` for `k ≥ 3`; note that the naive `pairWord (tower (k-1)) (tower (k+1))` generalization of `GeminiWitnessForwardFirstCase` fails at `k = 3` because `2^q - 16` sits inside `(2^q - 2^16, 2^q - 2)` with `actN N (pairWord 4 q) 16 = tower 5 < N`).

---

## 4. Verbatim `#print axioms` Output

Command:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardSplitBoundComplete.lean
```

Output:
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_residue_gt_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_residue_eq_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.dot_floor_seed_residue_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.split_dot_retract_gt_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.split_low_gt_floor_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.floor_good_lift_residue_lt_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.cut_crossing_base_forces_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_forces_top_break_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_spawns_top_bad_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.good_cut_crossing_at_firstFork_spawns_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.no_good_cut_crossing_at_firstFork_of_no_top_break' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.top_break_cut_crossing_forces_prev_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.exists_firstBreak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.exists_firstSeedLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstFork_le_firstBreak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstBreak_dyadic_suffix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.firstBreak_top_le_firstSeedLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete.strict_separation_blocks_good_firstFork_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
