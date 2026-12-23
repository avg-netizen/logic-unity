# E-CLOSURE (`S_E = C_E`): Transfinite Layer-End Frontier & Maximal `FixedBelow` Obstruction

- **Date:** 2026-12-23
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1519-gemini-e-closure-horizon.md`
- **Target:** `BLOCKED-OPUS56.md` item #5 — CLOSURE on `E` (`(iterCore hreg 1).1 = coreLimit hreg`), pushing past the `u = j_ω < l` frontier of `2026-12-23-JointPinsClosureHorizonOmega.lean`.
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiEClosureHorizon.lean` (module `LogicUnity.CrossRepo.GeminiEClosureHorizon`, compiles cleanly with zero errors/warnings against the repo as-is).

## Executive Status (Plain-Language Caveat)

**CLOSURE on `E` (`S_E = C_E`) remains OPEN.** This deliverable does **not** prove `(iterCore hreg 1).1 = coreLimit hreg`. Instead, it advances the contradiction frontier from `JointPinsClosure.gap_beyond_first_layer` (`j < l`) and the prior inbox $\omega$-layer climb (`j_ω < l` in `2026-12-23-JointPinsClosureHorizonOmega.lean`) unconditionally through **all transfinite `LayerEnd`s** inside `[j, l]` to two canonical landmarks `u_min ≤ u_max ≤ l`, and isolates an exhaustive **two-branch obstruction** at `u_max` (including an unconditional nested `SourceGeometry` on Branch B).

---

## Graded Claims & Verified Results

Every theorem below is **Lean-checked** (`LogicUnity.CrossRepo.GeminiEClosureHorizon`), using only `[propext, Classical.choice, Quot.sound]` (no `sorry`, no `native_decide`).

1. **[Lean-checked] Horizon-successor refutation without `MarkFromRoot` (`not_fixedBelow_horizon_succ`):**
   Starting from `MaxCofinalCover (o) d r t δ`, `FarRoof (o) d r a w k c l t δ`, and `LayerEnd c j` (`j ≤ l`), if `l ⋖ l'`, `FixedBelow d l' δ`, and no point in `[j, l')` is cofinal (`∀ z, j ≤ z → z < l' → ¬ReachCofinal z z`), then `False`.
   *Proof mechanism:* Builds `CofinalCover (o) d l'` directly from `B.cover`, `B.roof.local_seal`, `LayerEnd c j`, and the no-cofinal hypothesis; extracts `ActiveLevel (o) d l` via `CofinalCover.active` + `B.below.test_last`; establishes `l < t` via `QuietObstruction.high_witness` + `FixedBelow d l' δ`; establishes `ChainStop d d v m` on `[d, l]` via `B.stop_before` (for `v < j`) and `B.roof.base_pin` + `local_seal` + `LayerEnd` + `noC` (for `j ≤ v ≤ l`); and closes against `Xmax.bounds` at `l'`.

2. **[Lean-checked] Landmark 1 — Transfinite layer-end frontier (`gap_beyond_transfinite_layers`):**
   Under `Gap : (iterCore hreg 1).1 < coreLimit hreg`, there exists a unique least `u_min ∈ [j, l]` where `¬MarkFromRoot d r u_min ∨ ReachCofinal u_min u_min`, satisfying:
   - `j < u_min < l` and `¬Step u_min` (`u_min < l` follows from `lt_horizon_of_fixedBelow_nonstep` via `FixedBelow.further` and `B.top.top : IsGreatest {v | Reach r v} l`).
   - **Closure under `LayerEnd`:** `∀ v, j ≤ v → v < u_min → ∃ w', v < w' ∧ w' < u_min ∧ LayerEnd v w'` (strictly generalizing the $\omega$-chain `j_0 < j_1 < ... < j_ω` of `gap_beyond_omega_layers` to arbitrary transfinite iterations of `LayerEnd` below `u_min`).
   - **Full control on `[j, u_min)`:** Every `v ∈ [j, u_min)` satisfies `MarkFromRoot d r v`, `FixedBelow d v δ`, `¬ReachCofinal v v`, and (whenever `¬Step v`) `RowGuard d v t δ`.
   - **Structure at `u_min`:** `FixedBelow d u_min δ`, `FlatRoof d u_min`, `CofinalCover (o) d u_min`, `SpineStop d u_min`, `¬IncomingPin d u_min`, and the dichotomy:
     - either `ReachCofinal u_min u_min ∧ GuardTail d u_min t δ ∧ (AnyMotion (o) d u_min → SourceRow (o) d u_min t δ)`,
     - or `¬ReachCofinal u_min u_min ∧ ¬MarkFromRoot d r u_min ∧ RowGuard d u_min t δ`.

3. **[Lean-checked] Landmark 2 — Maximal `FixedBelow` obstruction & nested `SourceGeometry` (`gap_at_max_fixed_below`):**
   Defines `Sfixed = {v | j ≤ v ∧ v ≤ l ∧ (∀ z, j ≤ z → z ≤ v → FixedBelow d z δ) ∧ ∀ z, j ≤ z → z < v → ¬ReachCofinal z z}`. Since `Sfixed` is downward closed on `[j, l]` and closed under limits, the least element `m_out ≥ j` outside `Sfixed` must be a successor `u_max ⋖ m_out`, making `u_max` the **unique maximum** of `Sfixed` (`IsGreatest Sfixed u_max`) with `j < u_min ≤ u_max ≤ l`. At `u_max` we have `FixedBelow d z δ` for all `z ∈ [j, u_max]`, `¬ReachCofinal` on `[j, u_max)`, `CofinalCover (o) d u_max`, `SpineStop d u_max`, `¬IncomingPin d u_max`, and an exhaustive **two-branch obstruction**:
   - **Branch A (First Cofinal Limit):**
     `u_max < l ∧ ¬Step u_max ∧ ReachCofinal u_max u_max ∧ FlatRoof d u_max ∧ GuardTail d u_max t δ ∧ (AnyMotion (o) d u_max → SourceRow (o) d u_max t δ)`.
   - **Branch B (Concrete Jump Row + Nested `SourceGeometry`):**
     `¬ReachCofinal u_max u_max ∧ ¬MarkFromRoot d r u_max`, together with an explicit witness row `e : E n x y` satisfying `y n < δ`, `u_max < y n`, `Marked (Response n x y E E) (y n) d d`, `i < n`, `x i = u_max < y i ≤ l`, `FixThrough d n x y`, and `Marked (Response n x y E E) (y n) r r`.
     Moreover, at the greatest nonstep `w_lim ≤ u_max` with `FiniteLayer w_lim u_max` (`exists_nonstep_base_of_finiteLayer`):
     - `j < w_lim ≤ u_max`, `w_lim < l`, `¬Step w_lim`, `¬ReachCofinal w_lim w_lim`, `¬MarkFromRoot d r w_lim`, `FixedBelow d w_lim δ`, `RowGuard d w_lim t δ`;
     - **`¬Reach w_lim (y i)`** (if `Reach w_lim (y i)` held, `RowGuard d w_lim t δ` would mark `w_lim` in the row, and `marked_finite` + `FiniteLayer w_lim u_max` would force `x i = y i`, contradiction);
     - **Nested `SourceGeometry` (`sourceGeometry_of_unreached`):** there exist `p` (`p = r ∨ (j ≤ p ∧ p < w_lim)`, `¬Step p`) and `l_w` (`w_lim < l_w < y i ≤ l`) carrying a full `SourceGeometry (o) d p w_lim t δ l_w`.

4. **[Lean-checked] Auxiliary structural lemmas:**
   - `reachParent_of_noCofinal`: every nonstep, non-cofinal `u ∈ [j, l]` with no cofinal points in `[j, u)` has a nonstep `ReachParent p u` with `p = r ∨ (j ≤ p ∧ p < u)`.
   - `rowGuard_of_fixedBelow_noCofinal`: well-founded induction lifting `RowGuard d r t δ` across `reachParent_of_noCofinal` to every nonstep, non-cofinal `v ∈ [j, u]`.
   - `guardTail_of_fixedBelow_noCofinal` and `guardTail_sourceRow_of_spineStop`: constructs `GuardTail d u t δ` and `AnyMotion (o) d u → SourceRow (o) d u t δ` directly from `SpineStop d u` (without requiring `ClearLimits`).
   - `sourceGeometry_of_unreached`: constructs `SourceGeometry (o) d p w_lim t δ l_w` whenever `w_lim` fails to reach some `y_hi ∈ (w_lim, l]`.

---

## Remaining Open Frontier (Conjecture / Next Steps)

To finish `S_E = C_E` from `gap_at_max_fixed_below`, both branches at `u_max` remain to be refuted:

- **[Conjecture / Open] Closing Branch A (`u_max < l`, `ReachCofinal u_max u_max`):**
  `u_max` is the **first** cofinal point in `[j, l]` (so it is strictly above `c`, not covered by `[r, c]`, yet has `FixedBelow` on `[j, u_max]`, `FlatRoof d u_max`, `GuardTail d u_max t δ`, `SpineStop d u_max`, and `AnyMotion → SourceRow`). Refuting Branch A requires either ruling out cofinal points inside `(c, l)` above the first layer `j` (using `B.top` + `B.roof`), or showing `u_max` can be covered/absorbed into `CofinalCover` so `MaxCofinalCover` advances past `u_max`.
- **[Conjecture / Open] Closing Branch B (jump row `x i = u_max < y i ≤ l` + nested `SourceGeometry` at `w_lim`):**
  In Branch B, we have a concrete row `e : E n x y` with `FixThrough d n x y`, `Marked r r`, `x i = u_max`, `FiniteLayer w_lim u_max`, and a nested `SourceGeometry (o) d p w_lim t δ l_w` whose greatest reach `l_w` satisfies `w_lim < l_w < y i ≤ l`. Notice that `w_lim` is a nonstep limit with `¬MarkFromRoot d r w_lim` and `l_w < y i` — so `e` literally jumps **strictly past `w_lim`'s greatest reach `l_w`** while staying inside `≤ l` and fixing `d` and marking `r`. Refuting Branch B means showing that such a jump row (which must lower `w_lim` under `FixThrough d n x y` while keeping `r ≤ f r` and `f (y i) = u_max`) is blocked by the nested `SourceGeometry` at `w_lim` (or yields an interior roof / pin inside `(r, l)` contradicting `MaxCofinalCover`).

Note on a subtle detail caught during Lean formalization: `FixedBelow d u δ` is **not** trivially downward closed in `u` (since `v ≤ y n` does not imply `u ≤ y n`), so `Sfixed` explicitly tracks `∀ z, j ≤ z → z ≤ v → FixedBelow d z δ`, which is both downward closed and limit-closed.

---

## Verification & `#print axioms` Output

Command executed via Desktop Commander:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiEClosureHorizon.lean
```

Exit status: `0` (zero errors, zero warnings). Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiEClosureHorizon.not_fixedBelow_horizon_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosureHorizon.sourceGeometry_of_unreached' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosureHorizon.gap_beyond_transfinite_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiEClosureHorizon.gap_at_max_fixed_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
