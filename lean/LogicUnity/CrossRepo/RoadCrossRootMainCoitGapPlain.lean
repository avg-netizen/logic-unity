import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapLen
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain

/-!
# A disagreement at the length κ⁺ of L[V]: plain statements

The definitions are those of `RoadCrossRootMainPlainMeas`, `RoadCrossRootMainPlainDis`, `RoadCrossRootMainPlainMix` and `RoadCrossRootMainCoitBndPlain`. V is a normal measure on κ for all sets and functions, μ = `plusL V κ` is the κ⁺ of L[V].

* `disagree_at_plus`: **if μ has cofinality ω, there is a V' that is a normal measure on κ for L_μ[V'], with well-founded iterates along well-orders, and that disagrees with V on a set y in L_μ[V] and L_μ[V'].** The κ⁺ of L[V'] is then larger than μ.
So in `agree_exact` the condition "κ⁺ of L[V'] is at most d" cannot be left out in this case, not even for V' with well-founded iterates.
* `disagree_from_plus`: the form before the cut: a length d ≥ μ, and y already in L_μ[V] and L_μ[V'].
* `two_at_plus`: V itself has a small level of this length. So two small levels of the length μ disagree.
* `cof_lt`: if μ has cofinality ω, then μ < κ⁺. Nothing is said on when this is so. Nothing is proved for μ < κ⁺ of uncountable cofinality.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Sam (SmL fam)
open MainCoitPart.Mix (Bad)
open MainCoitPart.Bnd (plus)

set_option autoImplicit false

universe u

section
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (h : NormalAll V κ) (c : (plusL V κ).cof = ℵ₀)
include h c

/-- **At the length μ = κ⁺ of L[V]**, if μ has cofinality ω. -/
theorem disagree_at_plus : ∃ V' y, Differ κ V' (plusL V κ) y V ∧ plusL V κ < plusL V' κ := by
  obtain ⟨A, _, _, a, rfl⟩ := exists_place κ
  have e := fam_measure h
  rw [plusL_eq] at c ⊢
  rw [← e] at c
  obtain ⟨W, y, b, k⟩ := MainCoitPart.Gap.gap_exact h.measure c
  have d := differ_of h b
  rw [e] at d k
  exact ⟨W, y, d, by rw [plusL_eq]; exact k⟩

/-- The same with a length d ≥ μ; y is already in the levels of length μ. -/
theorem disagree_from_plus : ∃ V' d y, plusL V κ ≤ d ∧ Differ κ V' d y V ∧ y ∈ L V' (plusL V κ) ∧ y ∈ L V (plusL V κ) := by
  obtain ⟨V', y, d, -⟩ := disagree_at_plus h c
  exact ⟨V', _, y, le_rfl, d, d.mem, d.mem'⟩

/-- **Two small levels of the length μ that disagree**, that of V and another one. -/
theorem two_at_plus : ∃ V' y, SmallAt V κ (plusL V κ) ∧ SmallAt V' κ (plusL V κ) ∧ y ∈ L V (plusL V κ) ∧ y ∈ L V' (plusL V κ) ∧ y ∈ V' ∧ y ∉ V := by
  obtain ⟨V', y, k, -⟩ := disagree_at_plus h c
  exact ⟨V', y, self_small h k.small.lt k.small.card k.small.eps, k.small, k.mem', k.mem, k.large, k.not⟩

/-- Then μ < κ⁺. -/
theorem cof_lt : plusL V κ < (Order.succ κ.card).ord := by
  obtain ⟨V', y, k, -⟩ := disagree_at_plus h c
  exact Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr k.small.card)

end

/-- μ is an epsilon number: ω^μ = μ. -/
theorem plusL_eps {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (h : NormalAll V κ) : ω ^ plusL V κ = plusL V κ := by
  rw [plusL_eq]
  have T := MainCoitPart.Bnd.topd_of ((normal_iff V κ 1).mp (all_levels κ V h 1)) one_pos
  exact (MainCoitPart.ample_iff (MainCoitPart.Bnd.plus_pos T (closed_of h))).mp (MainCoitPart.Gap.long_plus T (closed_of h)).ample

end LogicUnity.CrossRepo.PlainMeas
