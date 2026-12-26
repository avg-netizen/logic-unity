-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAdditiveComponents; 11 of 861 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Proofs.N61.AdditiveSuccessor
import Proofs.N61.StrictRows

/-! (Text of the whole file in the library; not everything it names is kept here.)

# RnAdditiveComponents: Additive `R₁⁺`, `R₂⁺`, and `R₃⁺` `≤_k`-Component Partition, `lh_k`, Hard Walls, `κ`-Enumeration, and Initial Reduct Structure (II-6)

Advances Carlson (2001, 2009, 2011) and Wilken (2006, 2007, 2020) structural theory for
**additive** pattern presentations (`ad = true`: `presents (· ≤ 1) true`, `presents (· ≤ 2) true`,
`presents (· ≤ 3) true`), unconditionally in Lean (zero `sorry`, zero `native_decide`, standard
axioms `[propext, Classical.choice, Quot.sound]`):

1. **General `Laws`/`Closed`, Non-Principal Triviality, No Doubling Below `ε₀`, and Exact
   `nonEpsilonCap` Reach in Additive Presentations (`presents A true R`, `A 1`)**:
   - `additive_rowOne_eq_of_zero_or_not_principal` & `additive_isLh_self_of_zero_or_not_principal`:
     `0` and every non-additively-principal ordinal have trivial `≤₁`-reach (`lh₁(x) = x`).
   - `additive_not_double_of_lt_eps0`: no positive ordinal `x < ε₀` reaches its own double `x + x`.
   - `addR1_isLh_nonEpsilonCap` & `addR1_isLh_nonEpsilonCap_of_lt_eps0`: in `R₁⁺`, every
     non-epsilon ordinal `x` (`ω ^ x ≠ x`, in particular every `x < ε₀`) has exact `≤₁`-reach
     `lh₁(x) = nonEpsilonCap x`, and `addR1_wall_nonEpsilonCap_of_min1` gives `Wall (Q 1) (nonEpsilonCap x)`
     whenever `Min1 (Q 1) x`.
   - `additive_not_higher_of_min1`: no `≤₁`-minimal ordinal is a proper `<_k`-source (`k ≥ 2`) in
     any additive presentation admitting rows `1` and `k`.

2. **Complete Additive `R₁⁺` (`presents (· ≤ 1) true Q`) `≤₁`-Component Partition, Hard Walls,
   `howardThreshold` Exact `lh₁`, and `κ`-Enumeration**:
   - `addR1_laws`, `addR1_closed`: `Q 1` satisfies `Laws` and `Closed`.
   - `addR1_min1_mu`, `addR1_isGreatest_min1`: `μ = epsilonIntersectionMin` is the greatest
     `≤₁`-minimal ordinal in `R₁⁺`.
   - `addR1_root_eq_mu_iff`, `addR1_boundedReach_root_iff`, `addR1_wall_lt_mu`,
     `addR1_existsUnique_lh1_lt_mu`, `addR1_component_partition`: exact `≤₁`-component partition
     of `[0, μ)` into closed intervals `[κ, lh₁(κ)] ⊆ [0, μ)`, while `[μ, ∞)` collapses into
     the single unbounded component of `μ`.
   - `addR1_min1_sSup`: `{κ | Min1 (Q 1) κ}` is closed under suprema bounded above by `μ`.
   - `addR1_isKappaIndex_mu`, `addR1_kappaIndex_le_mu`: exact `κ`-enumeration of `R₁⁺` up to `μ`
     with `addR1KappaIndex Q ≤ μ`.
   - `additive_howardThreshold_exact_lh1`: in every additive `R_n⁺` (`n ≥ 1`), both
     `howardThreshold` and `howardPartner` have exact `lh₁ = howardPartner + howardPartner < μ`.

3. **Unconditional Additive `R₂⁺` (`presents (· ≤ 2) true R`) `≤₁`/`≤₂`-Components, First-Pair
   Hard Wall, `lh₁`/`lh₂`, and `additiveOrderTwoReach`**:
   - Global non-`<₂`-source of `Min1` (`addR2_not_rowTwo_of_min1`, and general `add_not_higher_of_min1`
     for all `k ≥ 2`): no `≤₁`-minimal ordinal is a proper `<_k`-source in any additive presentation.
   - Complete agreement of `Min1`, `root`, `Wall`, and `IsLh` between `R₂⁺` and `R₁⁺` below `μ`.
   - For the first strict `<₂`-pair `(a, b)` (`FirstStrictPair R 2 a b`):
     * `addR2_min1_mu`, `addR2_isLh_mu_b` (`lh₁(μ) = b`), `addR2_wall_b` (`Wall (R 1) b`).
     * `addR2_comp1_mu`: the `≤₁`-component of `μ` is `[μ, b]`, so `root (R 1) x = μ` for all
       `x ∈ [μ, b]` (in particular `root (R 1) a = μ` and `root (R 1) b = μ`), and no ordinal in
       `(μ, b]` is `≤₁`-minimal.
     * `addR2_isLeast_min1_gt_mu`: `b + 1` is the least `≤₁`-minimal ordinal strictly above `μ`.
     * `addR2_min2_of_lt_a`, `addR2_min2_a`, `addR2_lh2_a_eq_b`, `addR2_comp2_a`: exact 2-element
       `≤₂`-component `{a, b}` (`lh₂(a) = b`), and `addR2_min2_not_closed_at_limit` at `b`.
   - `addR2_min1_reach`, `addR2_isGreatest_min1`: `additiveOrderTwoReach` is the greatest
     `≤₁`-minimal ordinal of `R₂⁺`; `[0, additiveOrderTwoReach)` partitions into closed
     `≤₁`-components `[κ, lh₁(κ)]` and every `x < additiveOrderTwoReach` has `lh₂(x) ≤ lh₁(x) < additiveOrderTwoReach`.

4. **Additive `R₃⁺` (`presents (· ≤ 3) true R`) First Strict Pair, Initial Reduct, and Strict
   Separation Beyond `b + 1`**:
   - `first_additive_pair_three`: unconditional existence of `FirstStrictPair R 3 a₃ b₃`.
   - `additive_R3_agreement_to_target`: rows `0, 1, 2` of `R₃⁺` agree with `canon (· ≤ 2) true`
     at every target `y ≤ b₃`.
   - `additive_R3_source_cofinal_rowTwo_in_Q2` & `additive_R3_source_limit_of_rowTwo_limits_in_Q2`:
     `a₃` is a limit of `<₂`-predecessors and of `<₂`-limit points in `canon (· ≤ 2) true`.
   - `additive_R3_first_target_lt_source` & `additive_R3_first_wall_succ_lt_source`: `b + 1 < a₃`
     strictly (for the first `<₂`-pair `(a, b)` of `canon (· ≤ 2) true`), and `a₃ ≠ additiveOrderTwoReach`.
   - `additive_R3_transfers_first_pair_structure`: `R₃⁺` inherits `μ`'s exact `≤₁`-component `[μ, b]`,
     hard wall `b`, least next `≤₁`-minimal `b + 1`, and 2-element `≤₂`-component `{a, b}`.
-/

namespace LogicUnity.CrossRepo.RnAdditiveComponents

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Order (IsSuccLimit)

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. General `Laws`/`Closed` and Flat `[0, ε₀)` Rigidity in Additive Presentations -/

section AdditiveRowOneGeneral

variable {R : Rows} {A : ℕ → Prop}

/-- In any additive presentation admitting row 1, `0` and every non-additively-principal ordinal
have trivial `≤₁`-reach (`R 1 x y → y = x`) and `lh₁(x) = x`. -/
theorem additive_rowOne_eq_of_zero_or_not_principal (hR : presents A true R) (h1 : A 1)
    {x y : O} (hx : x = 0 ∨ ¬ IsPrincipal (· + ·) x) (hr : R 1 x y) : y = x := by
  have hle : x ≤ y := presented_row_le hR h1 hr
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hle (Ne.symm hne)
  rcases hx with rfl | hnp
  · exact (lt_irrefl (0 : O)) (positive_of_strict_rowOne hR h1 hlt hr)
  · exact hnp (rowOne_strict_principal hR h1 hlt hr)

end AdditiveRowOneGeneral

end LogicUnity.CrossRepo.RnAdditiveComponents
