import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoAbs

/-! audit-22: a well-ordered Ω with a normal measure has the order type of a cardinal, so "the points below x" are what the textbooks mean by an
ordinal below κ. `absolute_top`: over a measure with nothing above it every name is absolute. -/
namespace Audit22
open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell LogicUnity.CrossRepo.MainMeas
open Cardinal
universe u
variable {Ω : Type u} [LinearOrder Ω]

theorem order_type [WellFoundedLT Ω] (U : NormalMeasure Ω) : Ordinal.type (α := Ω) (· < ·) = (#Ω).ord := by
  refine le_antisymm (le_of_forall_lt fun γ hγ => ?_) (Cardinal.ord_le_type _)
  obtain ⟨x, rfl⟩ := Ordinal.typein_surj (α := Ω) (· < ·) hγ
  refine lt_ord.mpr ?_
  rw [Ordinal.card_typein]
  exact (cantor _).trans (two_pow_segment_lt U x)

/-- 2^#Ω bounds the number of all names, so `no_absolute_name` needs more measures than there are subsets of Ω; there are never more than 2^2^#Ω. -/
theorem card_measures : #(NormalMeasure Ω) ≤ 2 ^ (2 ^ #Ω : Cardinal.{u}) := by
  have : Function.Injective fun N : NormalMeasure Ω => {B | B ∈ N.U} := fun M N h => measure_ext fun A => Set.ext_iff.mp h A
  exact (mk_le_of_injective this).trans (by rw [mk_set, mk_set])

theorem absolute_top {W : NormalMeasure Ω} (top : ∀ U, ¬ MitchellLT W U) (w : DepMeasureName Ω) : Absolute W w := fun U h => (top U h).elim
end Audit22
#print axioms Audit22.order_type
#print axioms Audit22.card_measures
