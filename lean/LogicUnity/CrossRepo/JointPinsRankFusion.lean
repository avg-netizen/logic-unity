import LogicUnity.CrossRepo.JointPinsRankFinite

/-!
# Countable reflection inside a bounded domain

If countably many bounded sets have a common element after applying
a strong arrow, they already had a common element. The shared witness
may lie outside the range of the arrow.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon
variable {ho : IsSuccPrelimit o} {a : (horizon ho).Arrow}
local notation "κ" => firstMove a

def Common (l : Universe o) (w r : Space o) :=
  ∃ x, ∀ i, belongs l i → objMem i w → ∃ y, read r i = y ∧ objMem x y

theorem Form.common (l : J) (w r : I) :
    Form (o:=o) (fun x y => Common (y l) (x w) (x r)) := by
  unfold Common
  apply Form.exObj
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.value _ _ _) (Form.member _ _)

theorem Strong.pull_all (h : Strong a.val) {ι : Type*} [Countable ι] [Nonempty ι]
    (d : Set.Iio o) (T : ι → Space o) (b : ∀ i, (T i).val.rank ≤ d.val)
    {y : Space o} (p : ∀ i, objMem y (a.val (T i))) :
    ∃ x, ∀ i, objMem x (T i) := by
  obtain ⟨u,s⟩ := exists_surjective_nat ι
  obtain ⟨r,q⟩ := h.sequence d (T ∘ u) (fun n => b (u n))
  have w : Common (hierarchy o) (a.val (levels o h.omegaIndex)) (a.val r) := by
    rw [h.below (show h.omegaIndex < κ from h.above_omega)]
    refine ⟨y,fun i m l => ?_⟩
    obtain ⟨n,rfl⟩ := h.slot_of m l
    have e : read (a.val r) (a.val (h.slot n)) = a.val (read r (h.slot n)) :=
      Horizon.Logical.value a.prop.1 _ _
    rw [h.slot_fixed,q] at e
    exact ⟨_,e,p (u n)⟩
  have t : Common (hierarchy o) (levels o h.omegaIndex) r :=
    (h.form (Form.common () (0 : Fin 2) 1) ![levels o h.omegaIndex,r]).mpr w
  obtain ⟨x,r'⟩ := t
  refine ⟨x,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := s i
  obtain ⟨z,e,t⟩ := r' _ (in_hierarchy.mpr ⟨_,rfl⟩) (h.slot_lt n)
  rwa [show T (u n) = z from (q n).symm.trans e]

theorem Strong.pull_tests (h : Strong a.val) {ι : Type*} [Countable ι] [Nonempty ι]
    (d : Set.Iio o) (P : ι → Space o → Prop) {y : Space o}
    (p : ∀ i, objMem y (a.val (before d (P i)))) :
    ∃ x, ∀ i, P i x := by
  obtain ⟨x,w⟩ := h.pull_all d _ (fun i => rank_before d (P i)) p
  exact ⟨x,fun i => (mem_before.mp (w i)).2⟩


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.pull_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.pull_tests
