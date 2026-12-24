import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimMeasure

/-! Check for the audit: "the converse fails as soon as one subset of κ has no number" is false if the subset may lie outside L_δ[V].
For ample δ of small cardinality the converse holds for all V, and for all V some subset of κ has no number. -/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open Rel (low)
universe u
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A}

theorem no_number_small (small : #A < 2 ^ #(Iio c)) (U : Set (Set Ordinal.{u})) : ∃ X : Set (Iio c), ¬ Numb c U X := by
  by_contra H
  push Not at H
  have G : ∀ X : Set (Iio c), ∃ a : A, T (lift c U) (place a) = im c X := fun X => by
    obtain ⟨b, hb, e⟩ := H X
    obtain ⟨a, rfl⟩ := place_onto hb
    exact ⟨a, e⟩
  choose f hf using G
  have inj : Function.Injective f := fun X Y e => im_inj ((hf X).symm.trans ((congrArg (fun a => T (lift c U) (place a)) e).trans (hf Y)))
  exact absurd (Cardinal.mk_le_of_injective inj) (not_le.mpr (by rwa [Cardinal.mk_set]))

theorem flip_words (hE : Ample (typeLT A)) (small : #A < 2 ^ #(Iio c)) :
    (∀ V : Set ZFSet.{u}, (∀ x ∈ V, x ⊆ (place c).toZFSet) → IsMeasure c (low (place c) V) → NormalAt V (place c) (typeLT A)) ∧
      ∀ V : Set ZFSet.{u}, ∃ X : Set (Iio c), ¬ Numb c (low (place c) V) X :=
  ⟨fun _ s m => (normalAt_iff hE).mpr ⟨s, m⟩, fun _ => no_number_small small _⟩
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.flip_words
