# Row 11 (`MIXED-MINIMA`): Finite-Table Upper Bounds on the Seed via `j_(13)(j_(14))` and `j_(12)(j_(12))`

**Module:** `LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedSeedUpperJ13J14.lean`)  
**Claim:** `2026-12-25-0412-gemini-seed-upper-j13-j14.md` (`DONE`, `EXIT=0`, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`)

## Exact Lean Statements of the Main Theorems `[Lean]`

```lean
abbrev wordJ13J14 : LTerm := .dot (W 13) (W 14)
abbrev wordJ12J12 : LTerm := .dot (W 12) (W 12)

-- Section 2: Unconditional finite-table orbits (no Leveled, no I3)
theorem wordJ13J14_orbit {N : ℕ} (hN : 257 ≤ N) :
    sigN N wordJ13J14 = 4 ∧
      actN N wordJ13J14 4 = 256 ∧
      actN N wordJ13J14 256 = actN N (W 13) 16 ∧
      actN N wordJ13J14 (actN N (W 13) 16) = actN N (W 13) 256

theorem wordJ12J12_orbit {N : ℕ} (hN : 257 ≤ N) :
    sigN N wordJ12J12 = 4 ∧
      actN N wordJ12J12 4 = 256 ∧
      actN N wordJ12J12 256 = actN N (W 11) 4

-- Section 3: Under H : AppDyadicCritical.Leveled (total F, no I3)
noncomputable def actH (H : Leveled) (a : LTerm) (k : ℕ) : ℕ :=
  AppDyadicCritical.sig H (.dot a (AppDyadicCritical.dyadic k))
noncomputable def j13At16 (H : Leveled) : ℕ := actH H (W 13) 16
noncomputable def j13At256 (H : Leveled) : ℕ := actH H (W 13) 256
noncomputable def j11At4 (H : Leveled) : ℕ := actH H (W 11) 4
noncomputable def j13Orbit8 (H : Leveled) : ℕ := actH H wordJ13J14 (j13At256 H)
noncomputable def j13Orbit9 (H : Leveled) : ℕ := actH H wordJ13J14 (j13Orbit8 H)
noncomputable def j13OrbitU (H : Leveled) : ℕ := actH H wordJ13J14 (j13Orbit9 H)
noncomputable def j13Orbit10 (H : Leveled) : ℕ := actH H wordJ13J14 (j13OrbitU H)

theorem admitted_seed_j13_j14 (H : Leveled) :
    Admitted BOGainLimit.gainLimit
      [0, 1, 2, 4, 256, j13At16 H, j13At256 H, j13Orbit8 H, j13Orbit9 H, j13Orbit10 H]

theorem greedy_six_bounds (H : Leveled) {v w x y z : ℕ} (g : Greedy v w x y z) :
    2 ^ (2 ^ 2059) ≤ v ∧ v ≤ j13At16 H ∧ v ≤ j11At4 H

theorem least_seed_upper_bounds (H : Leveled) {ys : List ℕ}
    (l : Least BOGainLimit.gainLimit ys) :
    read ys 5 ≤ j13At16 H ∧
      read ys 5 ≤ j11At4 H ∧
      read ys 6 ≤ j13At256 H ∧
      read ys 7 ≤ j13Orbit8 H ∧
      read ys 8 ≤ j13Orbit9 H ∧
      read ys 9 ≤ j13Orbit10 H

theorem no_least_of_j13_beats_w (H : Leveled) {v w x y z : ℕ} (g : Greedy v w x y z)
    (h : j13At256 H < w) : ¬ ∃ ys, Least BOGainLimit.gainLimit ys
```

**Scope verdict:** This settles the claimed finite-table formalization question (lifting `RoadStem256` to all `N ≥ 257` and transferring the named upper bounds `v ≤ j_(13)(16)`, `v ≤ j_(11)(4)`, and the `j_(13)(j_(14))` 10-place admitted chart from the `I3` literature to finite tables / `Leveled` in Lean) `[Lean]`, and settles only the upper-bound side of Row 11 (`MIXED-MINIMA`), not the existence of a least chart for the seed.

## What Is Still Open

1. **Exact identification of `v`:** Whether `v = j13At16 H` (or whether a strictly smaller `Triple 4 256 u` exists) remains open `[conj]` (see `open-value/NOTE.md` §3–§5 `[source]`).
2. **Comparison of the two named witnesses:** Whether `j13At16 H < j11At4 H` holds under `Leveled` is not proved in Lean; the paper proof of `Σ < j_(11)(κ_3)` in `laver-table-results` (`endpoints.md` §3, commit `e293216`) uses `I3` `[source]`.
3. **Row 11 main question (`∃ ys, Least BOGainLimit.gainLimit ys`):** Still open `[conj]`. By `no_least_of_j13_beats_w` `[Lean]`, proving `j13At256 H < w` (where `Greedy v w x y z`) would refute existence of a least chart; conversely, establishing `Least` requires ruling out every smaller chart at places 6–10.

## Method & Additional Results

- **Section 1 (`orbit14_of_ge`, `orbit12_of_ge`, `orbit13_of_ge`, `orbit11_of_ge`, `actN_W12_256_eq_W11_4`) `[Lean]`:** Uses `sigN_project` and `actN_project` to lift `RoadStem256` (`N = 257`) to every `N ≥ 257` without `Leveled`, and derives `actN N (W 12) 256 = actN N (W 11) 4` from `succ_act` at `n = 11, u = 2`.
- **Section 2 (`triple_j13_16`, `quad_j13_16_256`, `admitted_seed_of_j13_j14`, `triple_j11_4`) `[Lean]`:** Applies `sigN_app`, `actN_app`, and `GeminiMixedSeedPlaces.orbit_chart_of_quad` to obtain unconditional finite-height `Triple`, `Quad`, and 10-place `Admitted` witnesses whenever the respective orbit image lies below `N`.
- **Section 3 (`greedy_seven_le_of_eq_j13`, `named_witness_lower_bounds`) `[Lean]`:** Under `Leveled`, records `2^(2^2059) ≤ j13At16 H < j13At256 H`, `tower (C2 16) ≤ j13At256 H`, `2^(2^2059) ≤ j11At4 H`, and `v = j13At16 H → w ≤ j13At256 H`. Literature lower bound `j_(11)(κ_3) ≥ γ_M` (`M = m_(ω+2)(2)`) is in R. Qi, `arXiv:2501.06733v5`, Prop. 1.3(1) `[source]`.

## Verbatim `#print axioms` Output `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.orbit14_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.orbit12_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.orbit13_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.orbit11_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.actN_W12_256_eq_W11_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.wordJ13J14_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.triple_j13_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.quad_j13_16_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.admitted_seed_of_j13_j14' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.wordJ12J12_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.triple_j11_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.triple_j13_at_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.quad_j13_at_16_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.triple_j11_at_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.admitted_seed_j13_j14' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.greedy_six_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.greedy_seven_le_of_eq_j13' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.named_witness_lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.least_seed_upper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedSeedUpperJ13J14.no_least_of_j13_beats_w' depends on axioms: [propext, Classical.choice, Quot.sound]
```
