-- Origin: logic-unity, module LogicUnity.CrossRepo.R3FirstBound; 42 of 162 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.R3FirstLaws
import LogicUnity.CrossRepo.R3FirstReduct

/-! # R3FirstBound

5 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.R3FirstBound:
`S2`, `S2_presents`, `exists_least_third_pair`, `third_source_ge_of_pureR2`.
-/

namespace LogicUnity.CrossRepo.R3FirstBound

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open LogicUnity.CrossRepo.R3FirstReduct LogicUnity.CrossRepo.R3FirstLaws

open scoped Ordinal

/-- Canonical pure R₂. -/
noncomputable abbrev S2 : Rows := canon (· ≤ 2) false

theorem S2_presents : presents (· ≤ 2) false S2 := presents_canon _ _

/-- A least-target `<₃`-pair exists as soon as some `<₃`-pair exists. -/
theorem exists_least_third_pair {R : Rows} {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ∃ a₀ c₀, a₀ < c₀ ∧ R 3 a₀ c₀ ∧ RowTargetsAbove R 3 c₀ ∧ c₀ ≤ c := by
  let X : Set Ord := {c | ∃ a, a < c ∧ R 3 a c}
  have hX : X.Nonempty := ⟨c, a, hac, h⟩
  obtain ⟨a₀, ha₀, h₀⟩ := csInf_mem hX
  refine ⟨a₀, sInf X, ha₀, h₀, fun p q hpq hr => csInf_le' ⟨p, hpq, hr⟩, csInf_le' ⟨a, hac, h⟩⟩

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
