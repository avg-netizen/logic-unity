# E Closure Advance: Horizon `BlockThrough`, Inactive-Limit Sealing, and Successor `ActiveLevel` Across Sealed Covers

Date: 2026-12-23
Agent: Antigravity
Module: `projects/logic-unity/lean/LogicUnity/CrossRepo/JointPinsClosureLimitHorizon.lean`
Builds on: `JointPinsClosureSkipExtend` (A-R2375)

## 1. Context & Bottleneck in A-R2375

In `JointPinsClosureSkipExtend.gap_maximal_protected_limit` (A-R2375), any hypothetical strict gap
`S_E < C_E` (`(iterCore hreg 1).1 < coreLimit hreg`) produces a maximal accumulating limit
`d < r* < a* < t` (`δ ≤ S_E`) of `ProtectedThroughAct (o) d c t δ` intervals such that:
- `PB : ProtectedBelow (o) d r* t δ`, `¬ Step r*`, `ReachParent d r*`,
- `G : SourceGeometry (o) d d r* t δ l` (`IsGreatest {z | Reach r* z} l`, `r* < l ≤ t`),
- `NoAge : ∀ z > l, ¬ Age d r* z`,
- first interior obstruction `a* ∈ (r*, t)` with `AnyMotion (o) d a*`, `InteriorE d a* t δ`,
  `EarlierSourceGeometryFrom (o) d r* a* t δ`, `RowsFrom (o) d r* a* t δ`,
- and `∀ c₀ ∈ [r*, a*), ¬ ActiveLevel (o) d c₀`.

In `JointPinsClosureSkipExtend`, `Act₀ : ActiveLevel (o) d c₀` was used at two places:
1. **Fixed-base sealing (`long_pin_block_above` / `InteriorE_sealed_above` / `roof_test_above` / `level_above`)**,
   where `f d = d` is fixed and `Act₀` was only used to deduce `r* ≤ f a` (and `BlockThrough d d c c`);
2. **Active-base displacement (`PinIntervalAbove.activeLevel`, `stop_above`, `rising_above`)**,
   where `ChainActive (o) d (f d)` allows `d < f d` and one must exclude `d < f d < r*`.

Note also: `PB.activeLevel` inside `ProtectedBelow` is **never consumed** anywhere in
`JointPinsClosureSkipBase`, `SkipStops`, `SkipClose`, `SkipRows`, or `SkipExtend` (outside
`ProtectedBelow.of_limit` propagating `PB.activeLevel` itself).

## 2. Main Verified Theorems (`JointPinsClosureLimitHorizon.lean`)

1. **`blockThrough_of_protected_limit`**:
   For *any* `PB : ProtectedBelow z₀ d r₀ t δ` with `Reach r₀ l` and `∀ z > l, ¬ Age d r₀ z`
   (hence unconditionally at every nonstep protected limit `r₀ < t`),
   **`BlockThrough d d r₀ l`** holds with test points `≤ l` — requiring **no** `ActiveLevel`.
   - *Proof idea*: For `l ⋖ b`, `¬ Age d r₀ b` (`¬ E 1 (d, r₀) (d, b)`) provides a finite set
     `B ⊆ [0, l]` with no `Response 1 (d, r₀) (d, b) E E B g`. On `T = {d, r₀, l} ∪ B`, if
     `PosCopy s d F f` (`T ⊆ F`) has `f d = d` and `f r₀ < r₀`, then `d < f r₀ < r₀` and
     `Reach (f r₀) (f l)` force `f l < r₀` by `PB.closed`, turning `f` into a forbidden
     `Response 1 (d, r₀) (d, b)` on `B`.

2. **`active_lowering_requires_unrowed_base`**:
   Even when `ChainActive (o) d (f d)` moves `d`, any `PosCopy` lowering `r₀` on
   `{o, d, r₀, l} ∪ BT ⊆ [0, l]` satisfies `d < f d < f r₀` and hence `f l < r₀` by `PB.closed`;
   applying `local_normalize_stop_base` (`restoreThrough d f`) forces
   `d < f d < f l < r₀` and `¬ SourceRow (o) d (f d) t δ`.

3. **`long_pin_block_above_of_horizon_le` & `InteriorE_sealed_above_of_horizon_le_interior`**:
   Replacing `Act₀` by `BlockThrough d d r₀ l`, whenever the raw long-pin roof `c` of
   `InteriorE d a t δ` satisfies `l ≤ c` (in particular whenever `l ≤ a`), `a` seals unconditionally
   into **`SealedInterior d a w k c t`** with `c < t` and `ImmediateBetween (o) d r₀ c`.

4. **`roof_blockThrough_from` & `roof_prefixLevel_from`**:
   Once `D : SealedInterior d a w k c t` holds above `r₀` (`r₀ < a`, `RowsFrom (o) d r₀ a t δ`),
   **both `BlockThrough d d c c` and `PrefixLevel d c` hold unconditionally** from `D.test` and
   `D.immediate_from` (with zero `ActiveLevel`!).
   - *Proof idea*: If `f d = d` and `f c < c`, `D.test` gives `r₀ < a ≤ f a`, and then
     `D.immediate_from` (`ImmediateBetween (o) d r₀ c`) applied to `Motion (o) (f c) (f a) (f w)`
     with `f c < c` forces `f w ⋖ f c`, contradicting `f w < f k < f c`.

5. **`inactive_protected_limit_horizon_package`**:
   At any inactive nonstep protected limit (`¬ AnyMotion (o) d r₀`), we unconditionally obtain:
   `l < a`, `BlockThrough d d r₀ l`, `BlockThrough d d l l` (via `SourceGeometry.relative`),
   `PrefixLevel d l`, and a full `SealedInterior d a w k c t` (`r₀ < l < a < c < t`) carrying
   `ImmediateBetween (o) d r₀ c`, `BlockThrough d d c c`, and `PrefixLevel d c`.

6. **`no_active_base_in_sealed_cover` & `activeLevel_succ_of_sealed_cover`**:
   Whenever `(d, r₀)` is covered by intervals `[r', c']` each carrying `ImmediateBetween (o) d r' c'`
   and reach-closure `(∀ v z, d < v → v ≤ c' → Reach v z → z ≤ c')` — both satisfied by every
   `SealedInterior` without `ActiveLevel`! — then for any `D : SealedInterior d a w k c t` above
   `r₀` (`r₀ < a`, `RowsFrom (o) d r₀ a t δ`) with `c ⋖ c_next ≤ t`:
   - the 8-point finite set `F₀ = {o, d, a, p, w, k, c, c_next} ⊆ [0, c_next]` forces
     **`f d = d ∨ r₀ ≤ f d`** for every `PosCopy` on `F ⊇ F₀` with `ChainActive (o) d (f d)`; and
   - **`ActiveLevel (o) d c_next` holds unconditionally at the immediate successor `c_next`!**

7. **`gap_maximal_protected_limit_horizon`**:
   Refines `gap_maximal_protected_limit` with `BlockThrough d d r* l` and the dichotomy between
   the fully roof-blocked inactive-limit branch (`¬ AnyMotion (o) d r*`) and the plain active-limit
   branch (`AnyMotion (o) d r* ∧ ¬ ReachCofinal r* r* ∧ ¬ IncomingPin d r* ∧ RowGuard d r* t δ`).

## 3. Exact Next Steps from This Checkpoint

Because `roof_blockThrough_from`, `roof_prefixLevel_from`, `no_active_base_in_sealed_cover`, and
`activeLevel_succ_of_sealed_cover` are now proved without `ActiveLevel (o) d c`:
1. **Finishing `ProtectedThrough d c t δ` across a sealed cover without `ActiveLevel (o) d c`**:
   - `high_above`, `no_over_above`, and `fixed_above` in `JointPinsClosureSkipExtend` only needed
     `BlockThrough d d c c` and `PrefixLevel d c`, which `roof_blockThrough_from` and
     `roof_prefixLevel_from` now supply unconditionally!
   - `stop_above` (`c < j ≤ t`, `j < l_roof`) has `c_next ≤ j < l_roof`, so `ActiveLevel (o) d c_next`
     from `activeLevel_succ_of_sealed_cover` directly supplies the test set `< l_roof`!
   - In `MarkedDrop` (`c < y n`, `y n < δ`): whenever `c_next < y n`, `ActiveLevel (o) d c_next`
     directly supplies the test set `< y n` in `rising_above`! Only the single boundary roof
     `y n = c_next` (`c ⋖ y n`) needs a direct check (where any interior index `i < n` already has
     `y i < c_next`, i.e., `x i < y i ≤ c`).
   - Once `ProtectedThrough d c t δ` holds at `y n = c_next`, combining `ProtectedThrough d c t δ`
     with `ActiveLevel (o) d c_next` immediately yields `ProtectedBelow` on `[d, c_next)` *with* an
     explicit anchor `ActiveLevel (o) d c_next` at its left endpoint `c_next`!
2. **Active-limit horizon comparison (`AnyMotion (o) d r₀` with `RowGuard d r₀ t δ`)**:
   - Check whether `AnyMotion (o) d r₀` + `¬ ReachCofinal r₀ r₀` + `¬ IncomingPin d r₀` +
     `RowGuard d r₀ t δ` forces `l ≤ c` (or `l < a`) for the first `InteriorE d a t δ` above `r₀`,
     which would allow a transfinite cover of `(d, t)` by `SealedInterior`s to pass *all* limit
     stages and reach `t` (contradicting `ProtectedBelow.not_top`, proving `S_E = C_E`), or else
     isolates the exact active-limit configuration where a counterexample would have to live.

## 4. Build & Axiom Verification

- Command: `lanes/main/agents-2026-12-23/tools/build.sh /tmp/build-e-limit-horizon-2.log "LogicUnity.CrossRepo.JointPinsClosureLimitHorizon"`
- Result: `Build completed successfully (4896 jobs). EXIT 0` (`Built LogicUnity.CrossRepo.JointPinsClosureLimitHorizon (7.9s)`, zero warnings, zero `sorry`, zero `native_decide`).
- Axiom audit (`#print axioms`, 10/10 strictly `[propext, Classical.choice, Quot.sound]`):
  - `blockThrough_of_protected_limit`
  - `active_lowering_requires_unrowed_base`
  - `long_pin_block_above_of_horizon_le`
  - `roof_blockThrough_from`
  - `roof_prefixLevel_from`
  - `InteriorE_sealed_above_of_horizon_le_interior`
  - `inactive_protected_limit_horizon_package`
  - `no_active_base_in_sealed_cover`
  - `activeLevel_succ_of_sealed_cover`
  - `gap_maximal_protected_limit_horizon`
