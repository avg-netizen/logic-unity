import LogicUnity.CrossRepo.RoadMixedMinimaStem
import LogicUnity.CrossRepo.RoadRankBNarrow
import LogicUnity.CrossRepo.JointPinsRankMeasure
import LogicUnity.CrossRepo.BOPathIntervalBare
/-! Audit 10: two rows of the roadmap in the exact form that the older theorems give.

* The charts of a tape of the stem and linked rows, cut to five addresses, are admitted charts of
  the stem with no hypothesis (`stem_of_chart`). That every admitted chart of the stem is reached
  is proved here from `Leveled` (`chart_iff`); `prefix_iff` speaks of the local test `Project`.
* The bound for tapes with short rows needs no lower bound on the length (`narrow_calls_all`):
  a valid tape has a row of length 3.
* The displays exist when some limit rank below the first universe has a moving elementary map
  (`full_of_rank`, `available_of_rank`): the library had this from a normal measure on a type of
  the lowest universe only. -/
namespace LogicUnity.CrossRepo.RoadPlainWitOld
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapePointwise
open AppDyadicCritical (Leveled)
open BOPath.Above.Product (stem Linked)

variable {xs ys : List ℕ} {P U : Pat}

/-- An admitted chart of the longer tape restricts to an admitted chart of the stem. -/
theorem stem_of_chart (v : Valid (stem++U)) (f : Linked U) (a : Admitted (stem++U) ys) :
    Admitted stem (ys.take 5) := by
  have five : (ys.take 5).length = 5 := by
    rw [List.length_take,a.length,List.length_append]
    change min 5 (3 + _ + 2) = 5
    omega
  exact (RoadMixedMinima.prefix_iff v f five).mp (restrict a (List.take_prefix 5 ys))

/-- Under `Leveled` the restricted charts are exactly the admitted charts of the stem. -/
theorem chart_iff (H : Leveled) (v : Valid (stem++U)) (f : Linked U) :
    (∃ ys, Admitted (stem++U) ys ∧ ys.take 5 = xs) ↔ Admitted stem xs := by
  constructor
  · rintro ⟨ys,a,rfl⟩
    exact stem_of_chart v f a
  · intro h
    have l : xs.length = 5 := h.length
    obtain ⟨ys,a,s⟩ := ((RoadMixedMinima.prefix_iff v f l).mpr h).extend H
    refine ⟨ys,a,?_⟩
    have e := List.prefix_iff_eq_take.mp s
    rw [l] at e
    exact e.symm

/-- A valid tape has a row of length 3. -/
theorem three_le (w : Valid P) {n : ℕ} (nar : ∀ r ∈ P, r.1.length ≤ n) : 3 ≤ n :=
  nar ([0,1,2],1) (w.starts.subset (by decide))

open BOPath.Interval in
/-- `narrow_calls` without its hypothesis `2 ≤ n`. -/
theorem narrow_calls_all {T : ReflectionCompletion.ImageSys Ordinal.{0}} {n : ℕ}
    {v : Fin (n+1) → Ordinal.{0}} (d : Displays T v) (w : Valid P)
    (nar : ∀ r ∈ P, r.1.length ≤ n) : BOPath.Projection.calls P < v 0 :=
  RoadRankB.narrow_calls d (by have := three_le w nar; omega) w nar

section Displays
open JointPinsRoom.Full.Limit.Stages.Hierarchy SubtleOmega Order

/-- A normal measure moves along an order isomorphism, also between universes. -/
noncomputable def moveMeasure {α : Type*} {β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (M : NormalMeasure α) : NormalMeasure β where
  U := M.U.map e
  tail b := by
    change e ⁻¹' Set.Ioi b ∈ M.U
    refine M.U.mem_of_superset (M.tail (e.symm b)) fun a h => ?_
    exact (e.symm_apply_lt).mp h
  countable H h := by
    change e ⁻¹' (⋂ n, H n) ∈ M.U
    rw [Set.preimage_iInter]
    exact M.countable (fun n => e ⁻¹' H n) h
  diag H h := by
    change e ⁻¹' {x | ∀ a < x, x ∈ H a} ∈ M.U
    refine M.U.mem_of_superset (M.diag (fun a => e ⁻¹' H (e a)) fun a => h (e a)) fun x t b l => ?_
    have := t (e.symm b) ((e.symm_apply_lt).mpr l)
    simpa using this

/-- The points below a point of an initial segment of the ordinals, as a small type. -/
noncomputable def belowIso {o : Ordinal.{0}} (k : Set.Iio o) : Set.Iio k ≃o k.val.ToType :=
  OrderIso.trans
    { toFun := fun x => ⟨x.val.val,x.prop⟩
      invFun := fun x => ⟨⟨x.val,(Set.mem_Iio.mp x.prop).trans k.prop⟩,x.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl } Ordinal.ToType.mk

variable {o : Ordinal.{0}}

/-- A moving elementary map of a limit rank gives all full positive displays of the native
image system. -/
theorem full_of_rank (ho : IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e) :
    BOPath.Interval.Full := fun k =>
  JointPinsFullDemandReduction.fullFactDemand_realizable_of_normalMeasure
    (moveMeasure (belowIso _) (rank_measure ho e h)) k

/-- Hence the bare displays of every size exist. -/
theorem available_of_rank (ho : IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e) :
    BOPath.Interval.Bare.Available :=
  BOPath.Interval.Bare.available (full_of_rank ho e h).feasible

end Displays

#print axioms full_of_rank
#print axioms available_of_rank
#print axioms stem_of_chart
#print axioms chart_iff
#print axioms narrow_calls_all
end LogicUnity.CrossRepo.RoadPlainWitOld
