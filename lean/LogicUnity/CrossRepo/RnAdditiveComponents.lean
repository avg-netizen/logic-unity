import LogicUnity.CrossRepo.FirstAdditivePair
import LogicUnity.CrossRepo.FirstTarget
import LogicUnity.CrossRepo.GlobalMove
import LogicUnity.CrossRepo.HowardThreshold
import LogicUnity.CrossRepo.HigherSourceTransfer
import LogicUnity.CrossRepo.RnKappaIndex
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnRowKComponents
import LogicUnity.CrossRepo.R3FirstReduct
import LogicUnity.CrossRepo.R3FirstLaws
import R1Calculator.Correctness

/-!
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

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Proofs.Dec8 (nonEpsilonCap rowOne_iff_nonEpsilonCap)
open LogicUnity.CrossRepo.RnKappaIndex
  (Laws Closed Wall Min1 IsLh BoundedReach root IsKappaIndex
   root_mem root_le_of root_le root_min wall_of_isLh wall_iff
   lh_lt_of_lt lh_lt_iff lh_injective root_eq_of_isLh exists_isLh)
open LogicUnity.CrossRepo.RnKappaRecursion
  (min1_zero component_mem_iff component_disjoint existsUnique_component_of_bounded
   min1_succ_of_wall isLeast_min1_gt_wall)
open LogicUnity.CrossRepo.RnRowKComponents
  (rowOne_closed_right rowTwo_closed_right rowK_closed_left
   MinK rootK CompK IsLhK minK_one_iff rootK_one_eq isLhK_one_iff
   rootK_mem rootK_le rootK_le_self rootK_minK exists_lh2_of_bddAbove_rowOne)
open LogicUnity.CrossRepo.R3FirstReduct
  (RowTargetsAbove lower_agreement_of_rowTargets)
open LogicUnity.CrossRepo.R3FirstLaws
  (rowTwo_preds_related third_source_rowTwo_cofinal third_source_limit_of_rowTwo_limits)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev Q1 : Rows := canon (· ≤ 1) true
private abbrev Q2 : Rows := canon (· ≤ 2) true
private theorem hQ1 : presents (· ≤ 1) true Q1 := presents_canon _ _
private theorem hQ2 : presents (· ≤ 2) true Q2 := presents_canon _ _
private noncomputable abbrev μ : O := epsilonIntersectionMin

/-! ### 1. General `Laws`/`Closed` and Flat `[0, ε₀)` Rigidity in Additive Presentations -/

section AdditiveRowOneGeneral

variable {R : Rows} {A : ℕ → Prop}

/-- Row 1 of any presentation admitting row 1 satisfies `Laws (R 1)`. -/
theorem rowOne_laws (hR : presents A true R) (h1 : A 1) : Laws (R 1) where
  refl a := row_reflexive hR one_pos h1 a
  le h := presented_row_le hR h1 h
  trans h12 h23 := rowOne_transitive hR h1 h12 h23
  between h13 h12 h23 := rowOne_between hR h1 h12 h23 h13

/-- Row 1 of any presentation admitting row 1 satisfies `Closed (R 1)`. -/
theorem rowOne_closed (hR : presents A true R) (h1 : A 1) : Closed (R 1) := by
  intro κ L hκL hcof
  by_cases hκ : κ = L
  · rw [hκ]; exact row_reflexive hR one_pos h1 L
  · have hlt : κ < L := lt_of_le_of_ne hκL hκ
    let S : Set O := {y | y < L ∧ R 1 κ y}
    have hS_ne : S.Nonempty := ⟨κ, hlt, row_reflexive hR one_pos h1 κ⟩
    have hS_bdd : BddAbove S := ⟨L, fun _ hy => hy.1.le⟩
    have hsup : sSup S = L := by
      apply le_antisymm (csSup_le hS_ne fun _ hy => hy.1.le)
      by_contra hlt'
      obtain ⟨y, hy1, hy2, hry⟩ := hcof (sSup S) (lt_of_not_ge hlt')
      exact hy1.not_ge (le_csSup hS_bdd ⟨hy2, hry⟩)
    rw [← hsup]
    exact rowOne_closed_right hR h1 hS_ne hS_bdd (fun _ hy => hy.2)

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

theorem additive_isLh_self_of_zero_or_not_principal (hR : presents A true R) (h1 : A 1)
    {x : O} (hx : x = 0 ∨ ¬ IsPrincipal (· + ·) x) : IsLh (R 1) x x :=
  ⟨row_reflexive hR one_pos h1 x, fun _ hy =>
    (additive_rowOne_eq_of_zero_or_not_principal hR h1 hx hy).le⟩

/-- Every ordinal strictly below `ε₀` is non-epsilon (`ω ^ x ≠ x`). -/
theorem omega0_opow_ne_self_of_lt_eps0 {x : O} (hx : x < ε₀) : (ω : O) ^ x ≠ x := by
  intro heps
  have hmem : x ∈ Set.range (Ordinal.veblen 1) := by
    rw [Ordinal.mem_range_veblen one_ne_zero]
    intro b hb
    have hb0 : b = 0 := Order.lt_one_iff.mp hb
    subst hb0
    simpa [Ordinal.veblen_zero] using heps
  obtain ⟨α, rfl⟩ := hmem
  exact hx.not_ge ((Ordinal.isNormal_veblen 1).monotone zero_le)

/-- In any additive presentation admitting row 1, no positive ordinal strictly below `ε₀` reaches
its own double (`¬ R 1 x (x + x)`). -/
theorem additive_not_double_of_lt_eps0 (hR : presents A true R) (h1 : A 1)
    {x : O} (hpos : 0 < x) (hx : x < ε₀) : ¬ R 1 x (x + x) := fun hdouble =>
  omega0_opow_ne_self_of_lt_eps0 hx (additive_double_necessary_general hR h1 hpos hdouble)

/-- In additive `R₁⁺`, every non-epsilon ordinal `x` (`ω ^ x ≠ x`, in particular every `x < ε₀`)
has exact `≤₁`-reach `lh₁(x) = nonEpsilonCap x`. -/
theorem addR1_isLh_nonEpsilonCap {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {x : O} (hne : (ω : O) ^ x ≠ x) : IsLh (Q 1) x (nonEpsilonCap x) := by
  refine ⟨(rowOne_iff_nonEpsilonCap hQ hne).mpr
    ⟨((rowOne_iff_nonEpsilonCap hQ hne).mp (row_reflexive hQ one_pos le_rfl x)).2, le_rfl⟩, ?_⟩
  intro y hy
  exact ((rowOne_iff_nonEpsilonCap hQ hne).mp hy).2

theorem addR1_isLh_nonEpsilonCap_of_lt_eps0 {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {x : O} (hx : x < ε₀) : IsLh (Q 1) x (nonEpsilonCap x) :=
  addR1_isLh_nonEpsilonCap hQ (omega0_opow_ne_self_of_lt_eps0 hx)

theorem addR1_wall_nonEpsilonCap_of_min1 {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {x : O} (hne : (ω : O) ^ x ≠ x) (hmin : Min1 (Q 1) x) : Wall (Q 1) (nonEpsilonCap x) :=
  wall_of_isLh (rowOne_laws hQ le_rfl) hmin (addR1_isLh_nonEpsilonCap hQ hne)

/-- **Global non-`<ₖ`-source of `Min1` in additive presentations (`k ≥ 2`)**:
no `≤₁`-minimal ordinal can be a proper `<_k`-source in any additive presentation admitting
rows `1` and `k`. -/
theorem additive_not_higher_of_min1 (hR : presents A true R) (h1 : A 1)
    {k : ℕ} (hk : 2 ≤ k) (hAk : A k) {x y : O} (hmin : Min1 (R 1) x) (hxy : x < y) :
    ¬ R k x y := by
  intro hrel
  have heps := (additive_higher_source_epsilon_cofinal hR h1 hk hAk hxy hrel).1
  have hpos : 0 < x := epsilon_pos heps
  obtain ⟨u, hux, _, hru⟩ := strict_higher_incoming_rowOne hR h1 hk hAk hxy hrel 0 hpos
  exact hmin u hux hru

end AdditiveRowOneGeneral

/-! ### 2. Complete Additive `R₁⁺` (`presents (· ≤ 1) true Q`) `≤₁`-Components, Hard Walls, and `κ`-Enumeration -/

section AdditiveR1Calibration

variable {Q : Rows}

theorem addR1_laws (hQ : presents (· ≤ 1) true Q) : Laws (Q 1) :=
  rowOne_laws hQ le_rfl

theorem addR1_closed (hQ : presents (· ≤ 1) true Q) : Closed (Q 1) :=
  rowOne_closed hQ le_rfl

/-- In additive `R₁⁺`, `μ = epsilonIntersectionMin` reaches every `y ≥ μ`. -/
theorem addR1_mu_reaches (hQ : presents (· ≤ 1) true Q) {y : O} (hy : μ ≤ y) : Q 1 μ y :=
  (one_row_least_unbounded hQ).1 y hy

/-- In additive `R₁⁺`, `μ = epsilonIntersectionMin` is `≤₁`-minimal. -/
theorem addR1_min1_mu (hQ : presents (· ≤ 1) true Q) : Min1 (Q 1) μ := by
  intro u hu hru
  have hub : u ∈ unboundedRowOne Q := fun y huy => by
    rcases le_total y μ with hyμ | hμy
    · exact rowOne_between hQ le_rfl huy hyμ hru
    · exact rowOne_transitive hQ le_rfl hru (addR1_mu_reaches hQ hμy)
  exact hu.not_ge ((one_row_least_unbounded hQ).2 hub)

/-- In additive `R₁⁺`, `μ = epsilonIntersectionMin` is the **greatest** `≤₁`-minimal ordinal. -/
theorem addR1_isGreatest_min1 (hQ : presents (· ≤ 1) true Q) :
    IsGreatest {κ : O | Min1 (Q 1) κ} μ := by
  refine ⟨addR1_min1_mu hQ, fun κ hκ => ?_⟩
  by_contra hgt
  exact hκ μ (lt_of_not_ge hgt) (addR1_mu_reaches hQ (lt_of_not_ge hgt).le)

/-- In additive `R₁⁺`, `root (Q 1) x = μ ↔ μ ≤ x`. -/
theorem addR1_root_eq_mu_iff (hQ : presents (· ≤ 1) true Q) (x : O) :
    root (Q 1) x = μ ↔ μ ≤ x := by
  constructor
  · intro h; rw [← h]; exact root_le (addR1_laws hQ) x
  · intro hx
    apply le_antisymm (root_le_of (addR1_mu_reaches hQ hx))
    by_contra hlt
    have hlt' : root (Q 1) x < μ := lt_of_not_ge hlt
    exact addR1_min1_mu hQ (root (Q 1) x) hlt'
      (rowOne_between hQ le_rfl hlt'.le hx (root_mem (addR1_laws hQ) x))

/-- In additive `R₁⁺`, every `x < μ` has bounded `≤₁`-reach. -/
theorem addR1_boundedReach_of_lt_mu (hQ : presents (· ≤ 1) true Q) {x : O} (hx : x < μ) :
    BoundedReach (Q 1) x := by
  have hnot : x ∉ unboundedRowOne Q := fun h => hx.not_ge ((one_row_least_unbounded hQ).2 h)
  simp only [unboundedRowOne, Set.mem_setOf_eq, not_forall] at hnot
  obtain ⟨c, hxc, hnc⟩ := hnot
  have hlt : x < c := lt_of_le_of_ne hxc (fun h => hnc (h ▸ row_reflexive hQ one_pos le_rfl x))
  exact ⟨c, hlt, hnc⟩

/-- In additive `R₁⁺`, `root (Q 1) x` has bounded `≤₁`-reach iff `x < μ`. -/
theorem addR1_boundedReach_root_iff (hQ : presents (· ≤ 1) true Q) (x : O) :
    BoundedReach (Q 1) (root (Q 1) x) ↔ x < μ := by
  constructor
  · intro ⟨c, hrc, hnc⟩
    by_contra hge
    have hμx : μ ≤ x := not_lt.1 hge
    rw [(addR1_root_eq_mu_iff hQ x).2 hμx] at hrc hnc
    exact hnc (addR1_mu_reaches hQ hrc.le)
  · intro hx
    exact addR1_boundedReach_of_lt_mu hQ ((root_le (addR1_laws hQ) x).trans_lt hx)

/-- In additive `R₁⁺`, every `≤₁`-wall lies strictly below `μ`. -/
theorem addR1_wall_lt_mu (hQ : presents (· ≤ 1) true Q) {H : O} (hW : Wall (Q 1) H) : H < μ := by
  by_contra hge
  have hμH : μ ≤ H := not_lt.1 hge
  exact hW μ hμH (H + 1) (lt_add_one H) (addR1_mu_reaches hQ (hμH.trans (lt_add_one H).le))

/-- In additive `R₁⁺`, every `x < μ` has a unique `lh₁(x) < μ`. -/
theorem addR1_existsUnique_lh1_lt_mu (hQ : presents (· ≤ 1) true Q) {x : O} (hx : x < μ) :
    ∃! H, IsLh (Q 1) x H ∧ H < μ := by
  obtain ⟨H, hH⟩ := exists_isLh (addR1_laws hQ) (addR1_closed hQ) (addR1_boundedReach_of_lt_mu hQ hx)
  have hHlt : H < μ := by
    by_contra hge
    have hμH : μ ≤ H := not_lt.1 hge
    exact addR1_min1_mu hQ x hx (rowOne_between hQ le_rfl hx.le hμH hH.1)
  exact ⟨H, ⟨hH, hHlt⟩, fun H' ⟨hH', _⟩ => hH'.unique hH⟩

/-- Complete additive-`R₁⁺` `≤₁`-component partition: every `x < μ` belongs to a unique closed
`≤₁`-component `[κ, lh₁(κ)] ⊆ [0, μ)`, while every `x ≥ μ` has `root (Q 1) x = μ`. -/
theorem addR1_component_partition (hQ : presents (· ≤ 1) true Q) (x : O) :
    (x < μ ∧ ∃! p : O × O, Min1 (Q 1) p.1 ∧ IsLh (Q 1) p.1 p.2 ∧
        p.1 ≤ x ∧ x ≤ p.2 ∧ p.2 < μ) ∨
    (μ ≤ x ∧ root (Q 1) x = μ) := by
  rcases lt_or_ge x μ with hx | hx
  · left
    refine ⟨hx, ?_⟩
    obtain ⟨p, ⟨h1, h2, h3, h4⟩, huniq⟩ :=
      existsUnique_component_of_bounded (addR1_laws hQ) (addR1_closed hQ)
        ((addR1_boundedReach_root_iff hQ x).2 hx)
    have hlt : p.2 < μ := addR1_wall_lt_mu hQ (wall_of_isLh (addR1_laws hQ) h1 h2)
    exact ⟨p, ⟨h1, h2, h3, h4, hlt⟩, fun q ⟨hq1, hq2, hq3, hq4, _⟩ => huniq q ⟨hq1, hq2, hq3, hq4⟩⟩
  · right
    exact ⟨hx, (addR1_root_eq_mu_iff hQ x).2 hx⟩

/-- In additive `R₁⁺`, `{κ | Min1 (Q 1) κ}` is closed under suprema of nonempty sets bounded
above by `μ`. -/
theorem addR1_min1_sSup (hQ : presents (· ≤ 1) true Q) {S : Set O}
    (hS : S.Nonempty) (hmin : ∀ κ ∈ S, Min1 (Q 1) κ) (hbdd : ∀ κ ∈ S, κ ≤ μ) :
    Min1 (Q 1) (sSup S) := by
  intro u hu hru
  have hS_bdd : BddAbove S := ⟨μ, hbdd⟩
  by_cases hmem : sSup S ∈ S
  · exact hmin _ hmem u hu hru
  · have hlt : ∃ κ ∈ S, u < κ := by
      by_contra hno
      push Not at hno
      exact hu.not_ge (csSup_le hS hno)
    obtain ⟨κ, hκS, huκ⟩ := hlt
    have hκ_le : κ ≤ sSup S := le_csSup hS_bdd hκS
    exact hmin κ hκS u huκ (rowOne_between hQ le_rfl huκ.le hκ_le hru)

/-- Helper: any epsilon number (`ω ^ b = b`) is a limit ordinal (`IsSuccLimit b`). -/
private lemma isSuccLimit_of_eps {b : O} (hb : (ω : O) ^ b = b) : IsSuccLimit b := by
  have hb0 : 0 < b := Proofs.N61.epsilon_pos hb
  have hlim : IsSuccLimit ((ω : O) ^ b) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hb0.ne'
  rwa [hb] at hlim

private abbrev addR1Min1Below (Q : Rows) := {κ : O // Min1 (Q 1) κ ∧ κ < μ}

private instance addR1Min1Below_small (Q : Rows) : Small.{0} (addR1Min1Below Q) :=
  small_of_injective (f := fun x : addR1Min1Below Q => (⟨x.1, x.2.2⟩ : Set.Iio μ))
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Set.Iio μ → O) h))

private def addR1Min1BelowLT (Q : Rows) :
    Shrink (addR1Min1Below Q) → Shrink (addR1Min1Below Q) → Prop :=
  fun a b => ((equivShrink (addR1Min1Below Q)).symm a).1 <
    ((equivShrink (addR1Min1Below Q)).symm b).1

private instance addR1Min1Below_isWellOrder (Q : Rows) :
    IsWellOrder (Shrink (addR1Min1Below Q)) (addR1Min1BelowLT Q) :=
  RelEmbedding.isWellOrder
    (⟨⟨fun a => ((equivShrink (addR1Min1Below Q)).symm a).1, fun _ _ h =>
      (equivShrink (addR1Min1Below Q)).symm.injective (Subtype.ext h)⟩, Iff.rfl⟩ :
      RelEmbedding (addR1Min1BelowLT Q) ((· < ·) : O → O → Prop))

/-- The `κ`-index of `μ = epsilonIntersectionMin` in additive `R₁⁺` (defined in `Ordinal.{0}` via
the `Small.{0}` subtype `{κ : O // Min1 (Q 1) κ ∧ κ < μ}`). -/
noncomputable def addR1KappaIndex (Q : Rows) : O :=
  Ordinal.type (addR1Min1BelowLT Q)

/-- `μ` has `κ`-index `addR1KappaIndex Q` in additive `R₁⁺`. -/
theorem addR1_isKappaIndex_mu (hQ : presents (· ≤ 1) true Q) :
    IsKappaIndex (Q 1) μ (addR1KappaIndex Q) := by
  refine ⟨addR1_min1_mu hQ, ⟨?_⟩⟩
  let r := addR1Min1BelowLT Q
  let e : addR1Min1Below Q ≃ Set.Iio (addR1KappaIndex Q) :=
    { toFun := fun a => ⟨Ordinal.typein r (equivShrink _ a), Ordinal.typein_lt_type r _⟩
      invFun := fun o => (equivShrink _).symm (Ordinal.enum r ⟨o.1, o.2⟩)
      left_inv := fun a => by simp [Ordinal.enum_typein]
      right_inv := fun o => Subtype.ext (by
        simp only [Equiv.apply_symm_apply]
        exact Ordinal.typein_enum r o.2) }
  refine OrderIso.ofRelIsoLT ⟨e, ?_⟩
  intro a b
  change Ordinal.typein r (equivShrink _ a) < Ordinal.typein r (equivShrink _ b) ↔ a.1 < b.1
  rw [Ordinal.typein_lt_typein r]
  change ((equivShrink _).symm (equivShrink _ a)).1 <
    ((equivShrink _).symm (equivShrink _ b)).1 ↔ a.1 < b.1
  simp

theorem addR1_kappaIndex_le_mu (hQ : presents (· ≤ 1) true Q) :
    addR1KappaIndex Q ≤ μ := by
  obtain ⟨e⟩ := (addR1_isKappaIndex_mu hQ).2
  have hle : ∀ o : Set.Iio (addR1KappaIndex Q), o.1 ≤ (e.symm o).1 := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      by_contra hlt
      have hlt' : (e.symm o).1 < o.1 := lt_of_not_ge hlt
      let o' : Set.Iio (addR1KappaIndex Q) := ⟨(e.symm o).1, hlt'.trans o.2⟩
      have ho' : o' < o := hlt'
      have h1 : o'.1 ≤ (e.symm o').1 := ih o' ho'
      have h2 : (e.symm o').1 < (e.symm o).1 := e.symm.strictMono ho'
      exact h2.not_ge h1
  by_contra hgt
  have hμlt : μ < addR1KappaIndex Q := lt_of_not_ge hgt
  have h1 := hle ⟨μ, hμlt⟩
  exact (e.symm ⟨μ, hμlt⟩).2.2.not_ge h1

/-- In every additive `R_n⁺` (`n ≥ 1`), `howardThreshold` and `howardPartner` both have exact
`≤₁`-reach `lh₁ = howardPartner + howardPartner`, strictly below `μ = epsilonIntersectionMin`. -/
theorem additive_howardThreshold_exact_lh1 {R : Rows} {n : ℕ}
    (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    IsLh (R 1) howardThreshold (howardPartner + howardPartner) ∧
    IsLh (R 1) howardPartner (howardPartner + howardPartner) ∧
    howardPartner + howardPartner < μ := by
  obtain ⟨hcap1, hcap2⟩ := howard_exact_caps hR hn
  have hlt_all := howard_iv6_comparison hQ1 ((iv6_exact_remaining μ).mpr rfl)
  refine ⟨⟨(hcap1.2 _ hcap1.1).2 le_rfl, fun y hy => (hcap1.2 y (presented_row_le hR hn hy)).1 hy⟩,
    ⟨(hcap2.2 _ hcap2.1).2 le_rfl, fun y hy => (hcap2.2 y (presented_row_le hR hn hy)).1 hy⟩,
    hlt_all.2.2.2⟩

end AdditiveR1Calibration

/-! ### 3. Unconditional Additive `R₂⁺` (`presents (· ≤ 2) true R`) `≤₁`/`≤₂`-Components, First-Pair Wall, and `additiveOrderTwoReach` -/

section AdditiveR2Components

variable {R : Rows}

theorem addR2_laws (hR : presents (· ≤ 2) true R) : Laws (R 1) :=
  rowOne_laws hR (by decide)

theorem addR2_closed (hR : presents (· ≤ 2) true R) : Closed (R 1) :=
  rowOne_closed hR (by decide)

/-- Global non-`<₂`-source of `Min1` in additive `R₂⁺`: no `≤₁`-minimal ordinal is a proper
`<₂`-source. -/
theorem addR2_not_rowTwo_of_min1 (hR : presents (· ≤ 2) true R) {κ y : O}
    (hmin : Min1 (R 1) κ) (hlt : κ < y) : ¬ R 2 κ y :=
  additive_not_higher_of_min1 hR (by decide) le_rfl le_rfl hmin hlt

/-- Below `μ`, `Min1` in `R₂⁺` agrees identically with `Min1` in `R₁⁺`. -/
theorem addR2_min1_iff_addR1_of_le_mu (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hx : x ≤ μ) :
    Min1 (R 1) x ↔ Min1 (Q1 1) x := by
  have hμb : μ ≤ b :=
    (intersection_lt_firstIncomingLimit.le.trans (first_additive_target_bounds hR P).1).trans P.1.le
  constructor
  · intro hm u hu hq
    exact hm u hu ((additive_agreement_to_target hR P x (hx.trans hμb) u).2 hq)
  · intro hm u hu hr
    exact hm u hu ((additive_agreement_to_target hR P x (hx.trans hμb) u).1 hr)

/-- Below `μ`, `root` in `R₂⁺` agrees with `root` in `R₁⁺`. -/
theorem addR2_root_eq_addR1_of_le_mu (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hx : x ≤ μ) :
    root (R 1) x = root (Q1 1) x := by
  have hμb : μ ≤ b :=
    (intersection_lt_firstIncomingLimit.le.trans (first_additive_target_bounds hR P).1).trans P.1.le
  unfold root
  congr 1
  ext κ
  exact additive_agreement_to_target hR P x (hx.trans hμb) κ

/-- In additive `R₂⁺`, `μ = epsilonIntersectionMin` remains `≤₁`-minimal. -/
theorem addR2_min1_mu (hR : presents (· ≤ 2) true R) : Min1 (R 1) μ := by
  obtain ⟨a, b, P⟩ := first_additive_pair hR
  exact (addR2_min1_iff_addR1_of_le_mu hR P le_rfl).2 (addR1_min1_mu hQ1)

/-- In additive `R₂⁺`, the exact `≤₁`-reach of `μ` is the first proper `<₂`-target `b`:
`lh₁(μ) = b`. -/
theorem addR2_isLh_mu_b (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) : IsLh (R 1) μ b := by
  have hcap := (first_additive_target_bounds hR P).2.2.1
  refine ⟨(hcap.2 b hcap.1).2 le_rfl, fun y hy => ?_⟩
  exact (hcap.2 y (presented_row_le hR (by decide) hy)).1 hy

/-- In additive `R₂⁺`, the first proper `<₂`-target `b` is an exact `≤₁`-hard-wall (`Wall (R 1) b`). -/
theorem addR2_wall_b (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) : Wall (R 1) b :=
  wall_of_isLh (addR2_laws hR) (addR2_min1_mu hR) (addR2_isLh_mu_b hR P)

/-- In additive `R₂⁺`, the `≤₁`-component of `μ` is the exact closed interval `[μ, b]`. -/
theorem addR2_comp1_mu (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) (y : O) :
    R 1 μ y ↔ μ ≤ y ∧ y ≤ b :=
  component_mem_iff (addR2_laws hR) (addR2_isLh_mu_b hR P) y

/-- In additive `R₂⁺`, every `x ∈ [μ, b]` has `root (R 1) x = μ`. In particular,
`root (R 1) a = μ` and `root (R 1) b = μ`. -/
theorem addR2_root_eq_mu_of_mem_Icc (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hμx : μ ≤ x) (hxb : x ≤ b) :
    root (R 1) x = μ := by
  have hrx : R 1 μ x := (addR2_comp1_mu hR P x).2 ⟨hμx, hxb⟩
  apply le_antisymm (root_le_of hrx)
  by_contra hlt
  have hlt' : root (R 1) x < μ := lt_of_not_ge hlt
  exact addR2_min1_mu hR (root (R 1) x) hlt'
    (rowOne_between hR (by decide) hlt'.le hμx (root_mem (addR2_laws hR) x))

theorem addR2_root_a (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) : root (R 1) a = μ :=
  addR2_root_eq_mu_of_mem_Icc hR P
    (intersection_lt_firstIncomingLimit.le.trans (first_additive_target_bounds hR P).1) P.1.le

theorem addR2_root_b (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) : root (R 1) b = μ :=
  addR2_root_eq_mu_of_mem_Icc hR P
    ((intersection_lt_firstIncomingLimit.le.trans (first_additive_target_bounds hR P).1).trans P.1.le)
    le_rfl

/-- No ordinal in `(μ, b]` is `≤₁`-minimal in `R₂⁺`. -/
theorem addR2_not_min1_Ioc (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hμx : μ < x) (hxb : x ≤ b) :
    ¬ Min1 (R 1) x := fun hm =>
  hm μ hμx ((addR2_comp1_mu hR P x).2 ⟨hμx.le, hxb⟩)

/-- `b + 1` is the least `≤₁`-minimal ordinal of `R₂⁺` strictly above `μ`. -/
theorem addR2_isLeast_min1_gt_mu (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) :
    IsLeast {κ : O | Min1 (R 1) κ ∧ μ < κ} (b + 1) := by
  have hμb : μ < b :=
    (intersection_lt_firstIncomingLimit.trans_le (first_additive_target_bounds hR P).1).trans P.1
  refine ⟨⟨min1_succ_of_wall (addR2_wall_b hR P), hμb.trans (lt_add_one b)⟩, ?_⟩
  rintro κ ⟨hmin, hμκ⟩
  by_contra hlt
  have hκb : κ ≤ b := by
    rw [← Order.succ_eq_add_one] at hlt
    exact Order.le_of_lt_succ (lt_of_not_ge hlt)
  exact addR2_not_min1_Ioc hR P hμκ hκb hmin

/-- Every `x < a` is `≤₂`-minimal with `lh₂(x) = x` in `R₂⁺`. -/
theorem addR2_min2_and_lh2_of_lt_a (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hx : x < a) :
    MinK R 2 x ∧ IsLhK R 2 x x := by
  refine ⟨fun u hu h2 => (P.2.2 u x hu h2).1.not_gt (hu.trans hx),
    row_reflexive hR (by decide) le_rfl x, fun y hy => ?_⟩
  rcases (presented_row_le hR le_rfl hy).eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact absurd (P.2.2 x y hlt hy).1 hx.not_ge

/-- The first `<₂`-source `a` is `≤₂`-minimal (`MinK R 2 a`). -/
theorem addR2_min2_a {a b : O}
    (P : FirstStrictPair R 2 a b) : MinK R 2 a :=
  fun u hu h2 => (P.2.2 u a hu h2).1.not_gt hu

/-- The exact `≤₂`-reach of the first `<₂`-source `a` is `b` (`lh₂(a) = b`). -/
theorem addR2_lh2_a_eq_b (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) : IsLhK R 2 a b := by
  refine ⟨P.2.1, fun y hy => ?_⟩
  by_contra hgt
  have hby : b < y := lt_of_not_ge hgt
  exact addR2_wall_b hR P a P.1.le y hby
    (presented_row_down hR (by decide) le_rfl (by decide) hy)

/-- The `≤₂`-component of the first `<₂`-source `a` in `R₂⁺` is the exact 2-element set `{a, b}`. -/
theorem addR2_comp2_a (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) (y : O) :
    R 2 a y ↔ y = a ∨ y = b := by
  constructor
  · intro hy
    rcases (presented_row_le hR le_rfl hy).eq_or_lt with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (le_antisymm ((addR2_lh2_a_eq_b hR P).2 y hy) (P.2.2 a y hlt hy).2)
  · rintro (hy | hy)
    · rw [hy]; exact row_reflexive hR (by decide) le_rfl a
    · rw [hy]; exact P.2.1

/-- Every `x ∈ (a, b)` is `≤₂`-minimal in `R₂⁺`, while `b` is not — proving `MinK R 2` is not
closed at limits in additive `R₂⁺`. -/
theorem addR2_min2_of_Ioo {a b : O}
    (P : FirstStrictPair R 2 a b) {x : O} (hxb : x < b) :
    MinK R 2 x :=
  fun u hu h2 => hxb.not_ge (P.2.2 u x hu h2).2

theorem addR2_not_min2_b {a b : O}
    (P : FirstStrictPair R 2 a b) : ¬ MinK R 2 b :=
  fun hm => hm a P.1 P.2.1

theorem addR2_min2_not_closed_at_limit (hR : presents (· ≤ 2) true R) {a b : O}
    (P : FirstStrictPair R 2 a b) :
    ∃ S : Set O, S.Nonempty ∧ BddAbove S ∧ (∀ x ∈ S, MinK R 2 x) ∧ ¬ MinK R 2 (sSup S) := by
  let S : Set O := {x : O | a < x ∧ x < b}
  have hb_lim : Order.IsSuccLimit b := by
    have hbJ : b ∈ allEpsLevels Q1 := first_additive_target_in_intersection hR P
    have hbeps : (ω : O) ^ b = b := level_epsilon 0 (hbJ 0)
    exact isSuccLimit_of_eps hbeps
  have hne : S.Nonempty := ⟨Order.succ a, Order.lt_succ a, hb_lim.succ_lt P.1⟩
  have hbdd : BddAbove S := ⟨b, fun _ hx => hx.2.le⟩
  have hsup : sSup S = b := by
    apply le_antisymm (csSup_le hne fun _ hx => hx.2.le)
    by_contra hlt
    have hlt' : sSup S < b := lt_of_not_ge hlt
    have ha_le : a ≤ sSup S := (Order.lt_succ a).le.trans (le_csSup hbdd ⟨Order.lt_succ a, hb_lim.succ_lt P.1⟩)
    have hnext : Order.succ (sSup S) < b := hb_lim.succ_lt hlt'
    exact (Order.lt_succ (sSup S)).not_ge
      (le_csSup hbdd ⟨ha_le.trans_lt (Order.lt_succ _), hnext⟩)
  exact ⟨S, hne, hbdd, fun _ hx => addR2_min2_of_Ioo P hx.2, hsup ▸ addR2_not_min2_b P⟩

/-- In additive `R₂⁺`, `additiveOrderTwoReach` is the least unbounded row-1 point, reaches every
`y ≥ additiveOrderTwoReach`, and is the **greatest** `≤₁`-minimal ordinal. -/
theorem addR2_reach_isLeast_unbounded (hR : presents (· ≤ 2) true R) :
    IsLeast (unboundedRowOne R) additiveOrderTwoReach := by
  obtain ⟨z, hz⟩ := additive_unbounded_has_least hR
  exact additiveOrderTwoReach_eq_any hR hz ▸ hz

theorem addR2_min1_reach (hR : presents (· ≤ 2) true R) : Min1 (R 1) additiveOrderTwoReach := by
  have hL := addR2_reach_isLeast_unbounded hR
  intro u hu hru
  have hub : u ∈ unboundedRowOne R := fun y huy => by
    rcases le_total y additiveOrderTwoReach with hyB | hBy
    · exact rowOne_between hR (by decide) huy hyB hru
    · exact rowOne_transitive hR (by decide) hru (hL.1 y hBy)
  exact hu.not_ge (hL.2 hub)

theorem addR2_isGreatest_min1 (hR : presents (· ≤ 2) true R) :
    IsGreatest {κ : O | Min1 (R 1) κ} additiveOrderTwoReach := by
  have hL := addR2_reach_isLeast_unbounded hR
  refine ⟨addR2_min1_reach hR, fun κ hκ => ?_⟩
  by_contra hgt
  exact hκ additiveOrderTwoReach (lt_of_not_ge hgt) (hL.1 κ (lt_of_not_ge hgt).le)

theorem addR2_root_eq_reach_iff (hR : presents (· ≤ 2) true R) (x : O) :
    root (R 1) x = additiveOrderTwoReach ↔ additiveOrderTwoReach ≤ x := by
  have hL := addR2_reach_isLeast_unbounded hR
  constructor
  · intro h; rw [← h]; exact root_le (addR2_laws hR) x
  · intro hx
    apply le_antisymm (root_le_of (hL.1 x hx))
    by_contra hlt
    have hlt' : root (R 1) x < additiveOrderTwoReach := lt_of_not_ge hlt
    exact addR2_min1_reach hR (root (R 1) x) hlt'
      (rowOne_between hR (by decide) hlt'.le hx (root_mem (addR2_laws hR) x))

/-- Every `x < additiveOrderTwoReach` has unique `lh₁(x) < additiveOrderTwoReach` and unique
`lh₂(x) ≤ lh₁(x) < additiveOrderTwoReach`. -/
theorem addR2_existsUnique_lh1_lh2_lt_reach (hR : presents (· ≤ 2) true R) {x : O}
    (hx : x < additiveOrderTwoReach) :
    (∃! H₁, IsLh (R 1) x H₁ ∧ H₁ < additiveOrderTwoReach) ∧
    (∃! H₂, IsLhK R 2 x H₂ ∧ H₂ < additiveOrderTwoReach) := by
  have hL := addR2_reach_isLeast_unbounded hR
  have hb : BoundedReach (R 1) x := by
    have hnot : x ∉ unboundedRowOne R := fun h => hx.not_ge (hL.2 h)
    simp only [unboundedRowOne, Set.mem_setOf_eq, not_forall] at hnot
    obtain ⟨c, hxc, hnc⟩ := hnot
    exact ⟨c, lt_of_le_of_ne hxc (fun h => hnc (h ▸ row_reflexive hR one_pos (by decide) x)), hnc⟩
  obtain ⟨H₁, hH₁⟩ := exists_isLh (addR2_laws hR) (addR2_closed hR) hb
  have hH₁lt : H₁ < additiveOrderTwoReach := by
    by_contra hge
    exact addR2_min1_reach hR x hx (rowOne_between hR (by decide) hx.le (not_lt.1 hge) hH₁.1)
  obtain ⟨H₂, hH₂⟩ := exists_lh2_of_bddAbove_rowOne hR (by decide) le_rfl
    ⟨H₁, fun y hy => hH₁.2 hy⟩
  have hH₂le : H₂ ≤ H₁ := hH₁.2 (presented_row_down hR (by decide) le_rfl (by decide) hH₂.1)
  refine ⟨⟨H₁, ⟨hH₁, hH₁lt⟩, fun H' ⟨hH', _⟩ => hH'.unique hH₁⟩,
    ⟨H₂, ⟨hH₂, hH₂le.trans_lt hH₁lt⟩, fun H' ⟨hH', _⟩ =>
      le_antisymm (hH₂.2 H' hH'.1) (hH'.2 H₂ hH₂.1)⟩⟩

end AdditiveR2Components

/-! ### 4. Additive `R₃⁺` (`presents (· ≤ 3) true R`) First Pair, Initial Reduct, and Separation -/

section AdditiveR3Initial

variable {R : Rows}

private theorem noEarlier3 (hR : presents (· ≤ 3) true R) {a b : O} (ab : R 1 a b)
    (none : ∀ x y, x < y → R 3 x y → a ≤ x) :
    ∀ x y, x < y → R 3 x y → b ≤ y := by
  intro x y xy edge
  by_contra! yb
  obtain ⟨g, B, _, L, H, _⟩ := ((rowOne_iff_finiteCopy hR (by decide) a b).mp ab).2 {x, y}
    (fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact xy.trans yb
      · exact (Finset.mem_singleton.mp hz).symm ▸ yb)
  have lt := lt_of_not_ge ((L y (by simp) x (by simp)).not.mp xy.not_ge)
  exact (B x (by simp)).not_ge (none _ _ lt ((H 3 le_rfl x (by simp) y (by simp)).mp edge))

/-- Every additive `R₃⁺` presentation has a first strict `<₃`-pair `(a₃, b₃)`. -/
theorem first_additive_pair_three (hR : presents (· ≤ 3) true R) :
    ∃ a₃ b₃, FirstStrictPair R 3 a₃ b₃ := by
  obtain ⟨u, _, v, _, _, uv, e⟩ := signed_core_strict_above hR (by decide : 0 < 3) le_rfl
    (anchor_mem_signed_core (anchor_zero _ _))
  obtain ⟨a₃, ⟨b, ab, edge⟩, least⟩ := wellFounded_lt.has_min {x : O | ∃ y, x < y ∧ R 3 x y}
    ⟨u, v, uv, e⟩
  have L : ∀ x y, x < y → R 3 x y → a₃ ≤ x :=
    fun x y xy e => le_of_not_gt (least x ⟨y, xy, e⟩)
  obtain ⟨b₃, ⟨ab₃, eb₃⟩, _⟩ := wellFounded_lt.has_min {y : O | a₃ < y ∧ R 3 a₃ y} ⟨b, ab, edge⟩
  have U := noEarlier3 hR (presented_row_down hR (by decide) le_rfl (by decide) eb₃) L
  exact ⟨a₃, b₃, ab₃, eb₃, fun x y xy e => ⟨L x y xy e, U x y xy e⟩⟩

/-- **Additive `R₃⁺` initial reduct**: rows `0, 1, 2` of any `presents (· ≤ 3) true R` agree
with `Q2 = canon (· ≤ 2) true` at every target `y ≤ b₃` (where `(a₃, b₃)` is the first
strict `<₃`-pair). -/
theorem additive_R3_agreement_to_target (hR : presents (· ≤ 3) true R) {a₃ b₃ : O}
    (P₃ : FirstStrictPair R 3 a₃ b₃) :
    ∀ y ≤ b₃, ∀ k ≤ 2, ∀ x, R k x y ↔ Q2 k x y :=
  lower_agreement_of_rowTargets (n := 2) hR hQ2 (fun p q hpq hrel => (P₃.2.2 p q hpq hrel).2)

/-- The first `<₃`-source `a₃` of `R₃⁺` is a limit of `<₂`-predecessors in `Q2 = canon (· ≤ 2) true`,
and also a limit of points in `Q2` that themselves have cofinal `<₂`-predecessors. -/
theorem additive_R3_source_cofinal_rowTwo_in_Q2 (hR : presents (· ≤ 3) true R) {a₃ b₃ : O}
    (P₃ : FirstStrictPair R 3 a₃ b₃) :
    (∀ p < a₃, ∃ x < a₃, p < x ∧ Q2 2 x a₃) ∧
    (∀ p < a₃, ∃ y < a₃, p < y ∧ ∀ q < y, ∃ x < y, q < x ∧ Q2 2 x y) := by
  have hagree := additive_R3_agreement_to_target hR P₃
  have hcof1 := third_source_rowTwo_cofinal hR (by decide) (by decide) le_rfl P₃.1 P₃.2.1
  have hcof2 := third_source_limit_of_rowTwo_limits hR (by decide) (by decide) le_rfl P₃.1 P₃.2.1
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hpx, hxa, h2⟩ := hcof1 p hp
    exact ⟨x, hxa, hpx, (hagree a₃ P₃.1.le 2 le_rfl x).1 h2⟩
  · obtain ⟨y, hpy, hya, hycof⟩ := hcof2 p hp
    refine ⟨y, hya, hpy, fun q hqy => ?_⟩
    obtain ⟨x, hqx, hxy, h2⟩ := hycof q hqy
    exact ⟨x, hxy, hqx, (hagree y (hya.le.trans P₃.1.le) 2 le_rfl x).1 h2⟩

/-- **Strict separation beyond the first additive `<₂`-pair and its hard wall**:
for the first `<₂`-pair `(a, b)` of `Q2 = canon (· ≤ 2) true` and the first `<₃`-pair `(a₃, b₃)`
of any additive `R₃⁺` presentation, `b + 1 < a₃` strictly, and `a₃ ≠ additiveOrderTwoReach`. -/
theorem additive_R3_first_wall_succ_lt_source (hR : presents (· ≤ 3) true R)
    {a b a₃ b₃ : O} (P₂ : FirstStrictPair Q2 2 a b) (P₃ : FirstStrictPair R 3 a₃ b₃) :
    b + 1 < a₃ ∧ a₃ ≠ additiveOrderTwoReach := by
  have ⟨hcof1, hcof2⟩ := additive_R3_source_cofinal_rowTwo_in_Q2 hR P₃
  have ha₃_pos : 0 < a₃ :=
    Proofs.N61.epsilon_pos
      (additive_higher_source_epsilon_cofinal hR (by decide) (by decide) le_rfl P₃.1 P₃.2.1).1
  -- First, `a₃` has a proper `<₂`-predecessor in `Q2`, so `b ≤ a₃`.
  obtain ⟨x₀, hx₀a, _, hx₀2⟩ := hcof1 0 ha₃_pos
  -- Next, `a₃` is a limit of `<₂`-targets `y < a₃` in `Q2`, so `b < a₃` strictly.
  obtain ⟨y₀, hy₀a, hy₀pos, hy₀cof⟩ := hcof2 0 ha₃_pos
  obtain ⟨z₀, hz₀y, _, hz₀2⟩ := hy₀cof 0 hy₀pos
  have hb_lt : b < a₃ := (P₂.2.2 z₀ y₀ hz₀y hz₀2).2.trans_lt hy₀a
  -- Since `a₃` is an epsilon number (hence a limit ordinal), `b < a₃` implies `b + 1 < a₃`.
  have ha₃_lim : Order.IsSuccLimit a₃ :=
    isSuccLimit_of_eps
      (additive_higher_source_epsilon_cofinal hR (by decide) (by decide) le_rfl P₃.1 P₃.2.1).1
  have hsucc_lt : b + 1 < a₃ := by
    rw [← Order.succ_eq_add_one]
    exact ha₃_lim.succ_lt hb_lt
  -- Moreover `a₃ ≠ additiveOrderTwoReach` since `additiveOrderTwoReach` is `≤₁`-minimal in `Q2`.
  have hne : a₃ ≠ additiveOrderTwoReach := by
    intro heq
    subst heq
    exact addR2_min1_reach hQ2 x₀ hx₀a
      (presented_row_down hQ2 (by decide) le_rfl (by decide) hx₀2)
  exact ⟨hsucc_lt, hne⟩

/-- Every additive `R₃⁺` presentation inherits `μ`'s exact `≤₁`-component `[μ, b]`, hard wall `b`,
least next `≤₁`-minimal ordinal `b + 1`, and 2-element `≤₂`-component `{a, b}` (and every `x < a₃`
is `≤₃`-minimal with `lh₃(x) = x`). -/
theorem additive_R3_transfers_first_pair_structure (hR : presents (· ≤ 3) true R)
    {a b a₃ b₃ : O} (P₂ : FirstStrictPair Q2 2 a b) (P₃ : FirstStrictPair R 3 a₃ b₃) :
    Min1 (R 1) μ ∧ IsLh (R 1) μ b ∧ Wall (R 1) b ∧
    IsLeast {κ : O | Min1 (R 1) κ ∧ μ < κ} (b + 1) ∧
    (∀ y, R 2 a y ↔ y = a ∨ y = b) ∧
    (∀ x < a₃, MinK R 3 x ∧ IsLhK R 3 x x) := by
  have hagree := additive_R3_agreement_to_target hR P₃
  have hb1_lt : b + 1 < a₃ := (additive_R3_first_wall_succ_lt_source hR P₂ P₃).1
  have hb_le : b ≤ b₃ := ((lt_add_one b).trans hb1_lt).le.trans P₃.1.le
  have hb1_le : b + 1 ≤ b₃ := hb1_lt.le.trans P₃.1.le
  have hμ_le : μ ≤ b :=
    ((intersection_lt_firstIncomingLimit.le.trans (first_additive_target_bounds hQ2 P₂).1).trans P₂.1.le)
  have hmin_μ : Min1 (R 1) μ := fun u hu hru =>
    addR2_min1_mu hQ2 u hu ((hagree μ (hμ_le.trans hb_le) 1 (by decide) u).1 hru)
  have h1_μb : R 1 μ b := (hagree b hb_le 1 (by decide) μ).2 (addR2_isLh_mu_b hQ2 P₂).1
  have hlh_μb : IsLh (R 1) μ b := by
    refine ⟨h1_μb, fun y hy => ?_⟩
    by_contra hgt
    have hby : b < y := lt_of_not_ge hgt
    have hb1y : b + 1 ≤ y := Order.add_one_le_of_lt hby
    have h1_μb1 : R 1 μ (b + 1) :=
      rowOne_between hR (by decide) (hμ_le.trans (lt_add_one b).le) hb1y hy
    have hq_μb1 : Q2 1 μ (b + 1) := (hagree (b + 1) hb1_le 1 (by decide) μ).1 h1_μb1
    exact (lt_add_one b).not_ge ((addR2_isLh_mu_b hQ2 P₂).2 hq_μb1)
  have hwall_b : Wall (R 1) b := wall_of_isLh (rowOne_laws hR (by decide)) hmin_μ hlh_μb
  have hleast_b1 : IsLeast {κ : O | Min1 (R 1) κ ∧ μ < κ} (b + 1) := by
    have hμb : μ < b :=
      (intersection_lt_firstIncomingLimit.trans_le (first_additive_target_bounds hQ2 P₂).1).trans P₂.1
    refine ⟨⟨min1_succ_of_wall hwall_b, hμb.trans (lt_add_one b)⟩, ?_⟩
    rintro κ ⟨hminκ, hμκ⟩
    by_contra hlt
    have hκb : κ ≤ b := by
      rw [← Order.succ_eq_add_one] at hlt
      exact Order.le_of_lt_succ (lt_of_not_ge hlt)
    exact hminκ μ hμκ (rowOne_between hR (by decide) hμκ.le hκb h1_μb)
  have hcomp2 : ∀ y, R 2 a y ↔ y = a ∨ y = b := by
    intro y
    constructor
    · intro hy
      have hyb : y ≤ b := by
        by_contra hgt
        exact hwall_b a P₂.1.le y (lt_of_not_ge hgt)
          (presented_row_down hR (by decide) (by decide) (by decide) hy)
      exact (addR2_comp2_a hQ2 P₂ y).1 ((hagree y (hyb.trans hb_le) 2 le_rfl a).1 hy)
    · rintro (hy | hy)
      · rw [hy]; exact row_reflexive hR (by decide) (by decide) a
      · rw [hy]; exact (hagree b hb_le 2 le_rfl a).2 P₂.2.1
  have hmin3 : ∀ x < a₃, MinK R 3 x ∧ IsLhK R 3 x x := by
    intro x hx
    refine ⟨fun u hu h3 => (P₃.2.2 u x hu h3).1.not_gt (hu.trans hx),
      row_reflexive hR (by decide) le_rfl x, fun y hy => ?_⟩
    rcases (presented_row_le hR le_rfl hy).eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact absurd (P₃.2.2 x y hlt hy).1 hx.not_ge
  exact ⟨hmin_μ, hlh_μb, hwall_b, hleast_b1, hcomp2, hmin3⟩

end AdditiveR3Initial

/-! ### 5. `R1Calculator` `< ε₀` Verification (`by decide`): Pure `R₁` vs. Additive `R₁⁺` Contrast -/

section R1CalculatorChecks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩
private def noteOmegaPowOmega : NONote := ⟨ONote.oadd noteOmega.val 1 ONote.zero, by decide⟩
private def noteOmegaPowOmegaEnd : NONote := ⟨ONote.oadd noteOmega.val 1 noteOmegaPlus1.val, by decide⟩

/-- In pure `R₁`, `ω` has proper `<₁`-reach `ω + 1`, `ω²` reaches `ω² + 2`, and `ω^ω` reaches
`ω^ω + ω + 1` (while in additive `R₁⁺`, `addR1_isLh_nonEpsilonCap_of_lt_eps0` gives
`lh₁(x) = nonEpsilonCap x` for all `x < ε₀`, and `additive_not_double_of_lt_eps0` proves no
`0 < x < ε₀` reaches `x + x` in any additive presentation). -/
theorem r1calc_pure_omega_endpoint : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1calc_pure_omega_reaches_succ : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1calc_pure_omegaSq_endpoint : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1calc_pure_omegaPowOmega_endpoint :
    endpoint noteOmegaPowOmega.val = noteOmegaPowOmegaEnd.val := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnAdditiveComponents

#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_rowOne_eq_of_zero_or_not_principal
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_isLh_self_of_zero_or_not_principal
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.omega0_opow_ne_self_of_lt_eps0
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_not_double_of_lt_eps0
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_isLh_nonEpsilonCap
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_isLh_nonEpsilonCap_of_lt_eps0
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_wall_nonEpsilonCap_of_min1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_not_higher_of_min1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_min1_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_isGreatest_min1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_root_eq_mu_iff
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_boundedReach_root_iff
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_wall_lt_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_existsUnique_lh1_lt_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_component_partition
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_min1_sSup
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_isKappaIndex_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR1_kappaIndex_le_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_howardThreshold_exact_lh1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_not_rowTwo_of_min1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_min1_iff_addR1_of_le_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_root_eq_addR1_of_le_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_min1_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_isLh_mu_b
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_wall_b
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_comp1_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_root_eq_mu_of_mem_Icc
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_isLeast_min1_gt_mu
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_min2_and_lh2_of_lt_a
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_min2_a
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_lh2_a_eq_b
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_comp2_a
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_min2_not_closed_at_limit
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_isGreatest_min1
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_root_eq_reach_iff
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.addR2_existsUnique_lh1_lh2_lt_reach
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.first_additive_pair_three
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_R3_agreement_to_target
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_R3_source_cofinal_rowTwo_in_Q2
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_R3_first_wall_succ_lt_source
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.additive_R3_transfers_first_pair_structure
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.r1calc_pure_omega_endpoint
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.r1calc_pure_omega_reaches_succ
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.r1calc_pure_omegaSq_endpoint
#print axioms LogicUnity.CrossRepo.RnAdditiveComponents.r1calc_pure_omegaPowOmega_endpoint

