import LogicUnity.CrossRepo.R3FirstReduct
import LogicUnity.CrossRepo.R3FirstLaws
import LogicUnity.CrossRepo.RnFirstPairWitness

/-!
# R3FirstBound: first landmarks of pure R₃

For every pure-R₃ presentation `presents (· ≤ 3) false R`:

* every proper row-2 target is `≥ ε₀·(ω+1)` (`rowTwo_targets`);
* every proper `<₃`-source `a` satisfies `ε₀·(ω+1) < a`
  (`third_source_gt`), so no `<₃`-target is `≤ ε₀·(ω+1)+1`;
* rows 1 and 2 agree with canonical pure R₂ at every target
  `≤ ε₀·(ω+1)+1` (`agreement_through_first_pair`), and at every target up to
  the least `<₃`-target (`R3FirstReduct.lower_two_agreement_of_rowTargets`);
* the first `<₂`-pair of pure R₃ is pure R₂'s: `ε₀·ω <₂ ε₀·(ω+1)`, with the
  same `firstSource`/`firstTarget` (`firstPair_eq_R3`);
* at a least-target `<₃`-pair `(a, c)` the source is a limit of points that are
  proper suprema of their **pure-R₂** `<₂`-predecessors, and is itself one
  (`least_source_pureR2_profile`). Wilken's Theorem 21.5 (literature, not
  formalized) identifies the least points of those two kinds in pure R₂ as
  `υ_ω` and `υ_{ω²}`; this file reduces the R₃ lower bound `a ≥ υ_{ω²}` to
  that pure-R₂ statement.
-/

namespace LogicUnity.CrossRepo.R3FirstBound

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.R3FirstReduct LogicUnity.CrossRepo.R3FirstLaws
open LogicUnity.CrossRepo.RnFirstPairMinima
open scoped Ordinal

/-- Canonical pure R₂. -/
noncomputable abbrev S2 : Rows := canon (· ≤ 2) false

theorem S2_presents : presents (· ≤ 2) false S2 := presents_canon _ _

/-- The pure-R₂ first target `t = ε₀·(ω+1)`. -/
noncomputable abbrev t₂ : Ord := ε₀ * (ω + 1)

/-- Below a row-3 target threshold, proper row-2 pairs obey the pure-R₂
first-pair bounds. -/
theorem rowTwo_pair_bounds_below {R : Rows} {T : Ord} (hR : presents (· ≤ 3) false R)
    (hT : RowTargetsAbove R 3 T) {x v : Ord} (hxv : x < v) (hv : v ≤ T) (h : R 2 x v) :
    ε₀ * ω ≤ x ∧ t₂ ≤ v := by
  have hS : S2 2 x v := (lower_two_agreement_of_rowTargets hR hT v hv 2 le_rfl x).mp h
  exact ⟨RnSharpSourceBound.second_source_ge_epsilon_mul_omega S2_presents hxv hS,
    RnSharpTargetBound.second_target_ge_epsilon_mul_omega_succ S2_presents hxv hS⟩

/-- A least-target `<₃`-pair exists as soon as some `<₃`-pair exists. -/
theorem exists_least_third_pair {R : Rows} {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ∃ a₀ c₀, a₀ < c₀ ∧ R 3 a₀ c₀ ∧ RowTargetsAbove R 3 c₀ ∧ c₀ ≤ c := by
  let X : Set Ord := {c | ∃ a, a < c ∧ R 3 a c}
  have hX : X.Nonempty := ⟨c, a, hac, h⟩
  obtain ⟨a₀, ha₀, h₀⟩ := csInf_mem hX
  refine ⟨a₀, sInf X, ha₀, h₀, fun p q hpq hr => csInf_le' ⟨p, hpq, hr⟩, csInf_le' ⟨a, hac, h⟩⟩

/-- **All proper row-2 targets of pure R₃ are `≥ ε₀·(ω+1)`.** -/
theorem rowTwo_targets {R : Rows} (hR : presents (· ≤ 3) false R) :
    RnCorrespondenceCap.PairTargetsAbove R t₂ := by
  intro x v hxv h
  by_cases h3 : ∃ a c, a < c ∧ R 3 a c
  · obtain ⟨a, c, hac, hr⟩ := h3
    obtain ⟨a₀, c₀, h₀, hr₀, hT, -⟩ := exists_least_third_pair hac hr
    rcases le_or_gt v c₀ with hv | hv
    · exact (rowTwo_pair_bounds_below hR hT hxv hv h).2
    · obtain ⟨x', -, hx'a, hx'⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide)
        (by decide) h₀ hr₀ 0 (strict_row_source_isLimit hR (by decide : 0 < 3) (by decide)
          h₀ hr₀).bot_lt
      have := (rowTwo_pair_bounds_below hR hT hx'a (h₀.le) hx').2
      exact (this.trans h₀.le).trans hv.le
  · push Not at h3
    have hT : RowTargetsAbove R 3 v := fun p q hpq hr => absurd hr (h3 p q hpq)
    exact (rowTwo_pair_bounds_below hR hT hxv le_rfl h).2

/-- **Lower bound for every `<₃`-source:** `ε₀·(ω+1) < a`. -/
theorem third_source_gt {R : Rows} (hR : presents (· ≤ 3) false R) {a c : Ord}
    (hac : a < c) (h : R 3 a c) : t₂ < a := by
  have ha0 := (strict_row_source_isLimit hR (by decide : 0 < 3) (by decide) hac h).bot_lt
  obtain ⟨y, hy0, hya, hy⟩ := third_source_limit_of_rowTwo_limits hR (by decide) (by decide)
    (by decide) hac h 0 ha0
  obtain ⟨x, -, hxy, hx⟩ := hy 0 hy0
  exact (rowTwo_targets hR x y hxy hx).trans_lt hya

/-- No `<₃`-target lies at or below `ε₀·(ω+1)+1`. -/
theorem rowTargets3_succ {R : Rows} (hR : presents (· ≤ 3) false R) :
    RowTargetsAbove R 3 (Order.succ t₂) := fun _ _ hac h =>
  Order.succ_le_of_lt ((third_source_gt hR hac h).trans hac)

/-- **R₃ initial reduct, unconditional numeric form.** Rows 0–2 of every
pure-R₃ presentation agree with pure R₂ at all targets `≤ ε₀·(ω+1)+1`. -/
theorem agreement_through_first_pair {R : Rows} (hR : presents (· ≤ 3) false R) :
    ∀ b, b ≤ Order.succ t₂ → ∀ k, k ≤ 2 → ∀ a, (R k a b ↔ S2 k a b) :=
  lower_two_agreement_of_rowTargets hR (rowTargets3_succ hR)

/-- The pure-R₂ first pair is present in every pure-R₃ presentation. -/
theorem firstPair_witness_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    R 2 (ε₀ * ω) (ε₀ * ω + ε₀) := by
  have hle : ε₀ * ω + ε₀ ≤ Order.succ t₂ := by
    rw [show t₂ = ε₀ * ω + ε₀ from mul_add_one _ _]; exact Order.le_succ _
  exact (agreement_through_first_pair hR _ hle 2 le_rfl _).mpr
    (RnFirstPairWitness.firstPair_witness_of_presents' S2_presents)

/-- **The first `<₂`-pair of pure R₃ is `ε₀·ω <₂ ε₀·(ω+1)`**, as in pure R₂. -/
theorem firstPair_eq_R3 {R : Rows} (hR : presents (· ≤ 3) false R) :
    firstSource R = ε₀ * ω ∧ firstTarget R = t₂ := by
  have hw := firstPair_witness_R3 hR
  have hlt : ε₀ * ω < ε₀ * ω + ε₀ := RnTopPoint.w_lt_we
  have hne : HasStrictSecond R := ⟨_, _, hlt, hw⟩
  have hF := firstPair_minima hR (by decide : (1:ℕ) ≤ 3) (by decide : (2:ℕ) ≤ 3) hne
  have ht : t₂ = ε₀ * ω + ε₀ := mul_add_one _ _
  have hT : firstTarget R = t₂ := by
    apply le_antisymm
    · rw [ht]; exact firstTarget_le hlt hw
    · exact rowTwo_targets hR _ _ hF.lt hF.rel
  refine ⟨le_antisymm (firstSource_le hlt hw) ?_, hT⟩
  have hS : S2 2 (firstSource R) (firstTarget R) :=
    (agreement_through_first_pair hR _ (hT.le.trans (Order.le_succ _)) 2 le_rfl _).mp hF.rel
  exact RnSharpSourceBound.second_source_ge_epsilon_mul_omega S2_presents hF.lt hS

/-- **Reduction of `<₃`-sources to pure R₂.** If a `<₃`-source `a` lies at or
below a row-3 target threshold (e.g. `a` belongs to a least-target pair), `a` is a proper supremum of its pure-R₂ `<₂`-predecessors
and a limit of points with the same property. -/
theorem source_pureR2_profile {R : Rows} (hR : presents (· ≤ 3) false R)
    {a c T : Ord} (hac : a < c) (h : R 3 a c) (hT : RowTargetsAbove R 3 T) (haT : a ≤ T) :
    (∀ ρ < a, ∃ x, ρ < x ∧ x < a ∧ S2 2 x a) ∧
      (∀ ρ < a, ∃ y, ρ < y ∧ y < a ∧ ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) := by
  have hag := lower_two_agreement_of_rowTargets hR hT
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨x, h1, h2, h3⟩ := third_source_rowTwo_cofinal hR (by decide) (by decide)
      (by decide) hac h ρ hρ
    exact ⟨x, h1, h2, (hag a haT 2 le_rfl x).mp h3⟩
  · obtain ⟨y, h1, h2, h3⟩ := third_source_limit_of_rowTwo_limits hR (by decide) (by decide)
      (by decide) hac h ρ hρ
    refine ⟨y, h1, h2, fun q hq => ?_⟩
    obtain ⟨x, k1, k2, k3⟩ := h3 q hq
    exact ⟨x, k1, k2, (hag y (h2.le.trans haT) 2 le_rfl x).mp k3⟩

/-- **Conditional sharp source bound.** If in pure R₂ every proper limit of
points that are proper suprema of their `<₂`-predecessors is `≥ Y`
(Wilken 2020, Thm 21.5 + p. 432: `Y = υ_{ω²}`), then every `<₃`-source is
`≥ Y`. The hypothesis is a pure-R₂ statement. -/
theorem third_source_ge_of_pureR2 {R : Rows} (hR : presents (· ≤ 3) false R) {Y : Ord}
    (hY : ∀ a, Order.IsSuccLimit a →
      (∀ ρ < a, ∃ y, ρ < y ∧ y < a ∧ ∀ q < y, ∃ x, q < x ∧ x < y ∧ S2 2 x y) → Y ≤ a)
    {a c : Ord} (hac : a < c) (h : R 3 a c) : Y ≤ a := by
  have hlim := fun {a c : Ord} (hac : a < c) (h : R 3 a c) =>
    strict_row_source_isLimit hR (by decide : 0 < 3) (by decide) hac h
  obtain ⟨a₀, c₀, h₀, hr₀, hT, -⟩ := exists_least_third_pair hac h
  have hY₀ : Y ≤ a₀ := hY a₀ (hlim h₀ hr₀) (source_pureR2_profile hR h₀ hr₀ hT h₀.le).2
  rcases le_or_gt a c₀ with ha | ha
  · exact hY a (hlim hac h) (source_pureR2_profile hR hac h hT ha).2
  · exact (hY₀.trans h₀.le).trans ha.le

end LogicUnity.CrossRepo.R3FirstBound

#print axioms LogicUnity.CrossRepo.R3FirstBound.rowTwo_targets
#print axioms LogicUnity.CrossRepo.R3FirstBound.third_source_gt
#print axioms LogicUnity.CrossRepo.R3FirstBound.agreement_through_first_pair
#print axioms LogicUnity.CrossRepo.R3FirstBound.firstPair_eq_R3
#print axioms LogicUnity.CrossRepo.R3FirstBound.source_pureR2_profile
#print axioms LogicUnity.CrossRepo.R3FirstBound.third_source_ge_of_pureR2
