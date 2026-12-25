# Checkpoint Note: ZFC Refutation of Non-Cofinal Jump Branch B (`JointPinsClosureNoJumpBranch.lean`)

- **Date:** 2026-12-23
- **Agent:** Antigravity
- **Target:** E-CLOSURE (`S_E = C_E` vs `S_E < C_E`)
- **Module:** `projects/logic-unity/lean/LogicUnity/CrossRepo/JointPinsClosureNoJumpBranch.lean`
- **Verification:** `build.sh /tmp/build-no-jump3.log "LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch"` — `4905/4905 jobs`, `EXIT 0`, `6.6s` module build, zero warnings, zero `sorry`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all 10 checked theorems.

## Main Results Formalized

1. **Lifting `skip_parent_child_no_age` to arbitrary cuts `d ≤ p` (`skip_parent_child_no_age_le`, `no_age_above_unreached_in_band`):**
   Removes the `ChainActive (o) d p` requirement from `JointPinsClosure.skip_fix_from_parent` .. `skip_parent_child_no_age` (needing only `d ≤ p`), and proves that for every nonstep `v ∈ [j, u_hi]` (`u_hi ≤ l`) with parent `p` (`p = r ∨ (j ≤ p ∧ p < v)`) and nested `SG : SourceGeometry (o) d p v t δ l_v`, `∀ z > l_v, ¬ Age p v z` holds unconditionally.
2. **Relative parent-to-child blocking and `ReachParent` descent (`blockThrough_of_unreached_parent_child`, `exists_reaching_ancestor_blockThrough`):**
   Combines `¬ Age p v b_v` (`l_v ⋖ b_v`) with `RootGuard (o) d p k_p l_v` (`k_p ∈ {p, p⁺}`, via `restoreThrough k_p f`) to obtain `BlockThrough d p v l_v`. Well-founded induction along `ReachParent` from any nonstep `v ∈ [j, u_hi]` failing to reach `y_hi ∈ (v, l]` finds an ancestor `p*` (`p* = r ∨ (j ≤ p* ∧ p* < v)`) carrying `RowGuard d p* t δ`, `Reach p* y_hi`, and `BlockThrough d p* v l_cut` with `v < l_cut < y_hi`.
3. **Elimination of Non-Cofinal Jump Branch B (`no_jump_row_of_fixedBelow_noCofinal`, `fixedBelow_succ_of_noCofinal`):**
   Whenever `[j, u]` (`u ≤ l`) carries `FixedBelow` and has no cofinal points on `[j, u]`, no marked row below `δ` can move `x i = u` upward; hence `FixedBelow d u' δ` advances across `u ⋖ u'` without needing `MarkFromRoot`. In particular, **Branch B of `GeminiEClosureHorizon.gap_at_max_fixed_below` is impossible in ZFC**.
4. **Unconditional `GuardTail` direct pin + Branch A classification (`cofinal_horizon_marked_move`, `guardTail_pin_unconditional`, `guardTail_taller_unconditional`, `gap_forces_first_cofinal_horizon`):**
   Removes `AnyMotion (o) d j` from `GuardTail.pin` and `GuardTail.taller`, and proves that `S_E < C_E` unconditionally forces a first cofinal point `u ∈ (j, l)` (`ReachCofinal u u`, no cofinal points in `[j, u)`, `FixedBelow` on `[j, u]`) with greatest reach `l_u ∈ (u, l]`, where every marked row moving `x i = u` upward satisfies `FixThrough d n x y`, `y i ≤ l_u`, `Reach u (y i)`, `y i ⋖ y n`, and `Motion d (y n) u (y i)`, yielding the two-way dichotomy at `u ⋖ u_succ`:
   - **Quiet cofinal branch:** `FixedBelow d u_succ δ ∧ RowGuard d u t δ`
   - **Moving cofinal branch:** `∃ w_u k_u, u < w_u ∧ w_u < l_u ∧ Reach u w_u ∧ w_u ⋖ k_u ∧ k_u < δ ∧ Motion d k_u u w_u ∧ DirectPin u w_u k_u`.
