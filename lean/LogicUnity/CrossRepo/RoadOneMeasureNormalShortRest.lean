import LogicUnity.CrossRepo.RoadOneMeasureNormalShort

/-!
# One measure: short levels that `short_normal` does not cover

`short_not_long`: if κ has a normal measure on all its subsets, there is a small level L_d[V'] at κ (well-founded iterates, V' normal for L_d[V']) such that no W with the same level, (L_d[W], ∈, W) = (L_d[V'], ∈, V'),
is a normal measure at a length from κ⁺ of L[W] on. So `short_normal` does not apply to this level, also not with another W in place of V'. Where its iterate goes: `short_other` in `RoadOneMeasureBelow`, later.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal Set

set_option autoImplicit false

universe u

/-- **A short level whose measure goes no further.** -/
theorem short_not_long (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (hV : NormalAll V κ) : ∃ (V' : Set ZFSet.{u}) (d : Ordinal.{u}), SmallAt V' κ d ∧
    ∀ (W : Set ZFSet.{u}) (δ₀ : Ordinal.{u}), L W d = L V' d → (∀ z ∈ L V' d, z ∈ W ↔ z ∈ V') → NormalFor W κ δ₀ → ¬ succL W κ ≤ δ₀ := by
  obtain ⟨V', d, y, k⟩ := disagree_with_measure κ V hV
  refine ⟨V', d, k.small, fun W δ₀ e ag n l => k.not ?_⟩
  exact ((one_measure κ W V (long_plain n l) (fun δ => all_levels κ V hV δ) d).2 y (e ▸ k.mem)).mp ((ag y k.mem).mpr k.large)

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.short_not_long
