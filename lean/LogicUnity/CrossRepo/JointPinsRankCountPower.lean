import LogicUnity.CrossRepo.JointPinsRankThin
import LogicUnity.CrossRepo.JointPinsRankColoring

/-!
# Countable sequences code all subsets at a countable limit of measured cuts

Only the measure on the next cut is needed for the size estimate on
each piece.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

universe u

namespace Hierarchy

namespace Coloring

open Cardinal SubtleOmega

variable {X : Type u} [LinearOrder X]

theorem step {a b : X} (l : a < b) (M : NormalMeasure (Set.Iio b)) :
    #(Set (Set.Iio a)) < #(Set.Iio b) := by
  let f : Set.Iio a ↪ Set.Iio (⟨a,l⟩ : Set.Iio b) :=
    ⟨fun x => ⟨⟨x.val,x.prop.trans l⟩,x.prop⟩,
      fun _ _ e => Subtype.ext (congrArg (fun x => x.val.val) e)⟩
  have q := small M (⟨a,l⟩ : Set.Iio b)
  have u : #(Set (Set.Iio a)) ≤ #(Set (Set.Iio (⟨a,l⟩ : Set.Iio b))) := by
    rw [Cardinal.mk_set,Cardinal.mk_set]
    exact Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_of_injective f.injective)
  exact u.trans_lt q

theorem count_power (s : ℕ → X) (b : X) (inc : StrictMono s)
    (l : ∀ n, s n < b) (w : ∀ x < b, ∃ n, x < s n) (M : ∀ n, NormalMeasure (Set.Iio (s n))) :
    #(Set (Set.Iio b)) ≤ #(ℕ → Set.Iio b) := by
  classical
  have q (n) : Nonempty (Set (Set.Iio (s n)) ↪ Set.Iio b) :=
    (step (inc (Nat.lt_succ_self n)) (M (n+1))).le.trans
      (Cardinal.mk_le_mk_of_subset (Set.Iio_subset_Iio (l (n+1)).le))
  let g := fun n => (q n).some
  let d (n : ℕ) (x : Set.Iio (s n)) : Set.Iio b := ⟨x.val,x.prop.trans (l n)⟩
  refine Cardinal.mk_le_of_injective (f:=fun A : Set (Set.Iio b) => fun n => g n (d n ⁻¹' A)) ?_
  intro A B e
  ext x
  obtain ⟨n,m⟩ := w _ x.prop
  have y : d n ⁻¹' A = d n ⁻¹' B := (g n).injective (congrFun e n)
  exact Set.ext_iff.mp y ⟨x.val,m⟩

end Coloring

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Coloring.count_power
