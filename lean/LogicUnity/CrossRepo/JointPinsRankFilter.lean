import LogicUnity.CrossRepo.JointPinsRankSeed
import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-!
# The derived ultrafilter

Represent subsets of the ordinals below the first moved ordinal
by the corresponding subsets of the hierarchy of levels. Evaluate
their images at the old critical level.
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
local notation "K" => levels o (firstMove a)
local notation "D" => Set.Iio (firstMove a)

noncomputable def tagSet (S : Set (D)) : Universe o :=
  collect fun z => ∃ i ∈ S, levels o i.val = z

theorem tagBound (S : Set (D)) : (tagSet S).val.rank ≤ (κ).val := by
  apply rank_le_iff.mpr
  intro x m
  let z : Space o := ⟨x,lower (A:=tagSet S) m⟩
  have u : belongs (tagSet S) z := m
  obtain ⟨i,_,t⟩ := collected.mp u
  change z.val.rank < (κ).val
  rw [←t]
  exact rank_lt.mp (level_lt.mpr i.prop)

noncomputable def tag (S : Set (D)) : Space o :=
  ⟨(tagSet S).val,mem_vonNeumann.mpr ((tagBound S).trans_lt (κ).prop)⟩

theorem marked {S : Set (D)} {i : D} : objMem (levels o i.val) (tag S) ↔ i ∈ S := by
  change belongs (tagSet S) _ ↔ _
  rw [tagSet,collected]
  refine ⟨?_,fun m => ⟨i,m,rfl⟩⟩
  rintro ⟨j,m,t⟩
  exact (show j = i from Subtype.ext ((levels o).injective t)) ▸ m

def Big (a : (horizon ho).Arrow) (S : Set (Set.Iio (firstMove a))) :=
  objMem (levels o (firstMove a)) (a.val (tag S))

theorem Strong.big_univ (h : Strong a.val) : Big a Set.univ :=
  h.at_cut (I:=Unit) (fun v _ z => objMem z (v ())) (Form.member _ _)
    (fun _ => tag (a:=a) Set.univ) (fun i => marked.mpr (Set.mem_univ i))

theorem Strong.big_inter_iff (h : Strong a.val) (S T : Set (D)) :
    Big a (S ∩ T) ↔ Big a S ∧ Big a T :=
  h.at_cut (I:=Fin 3) (fun x _ z => objMem z (x 0) ↔ objMem z (x 1) ∧ objMem z (x 2))
    (Form.iff (Form.member _ _) (Form.conj (Form.member _ _) (Form.member _ _)))
    ![tag (S ∩ T),tag S,tag T] (fun i => by
      change objMem _ (tag (S ∩ T)) ↔ objMem _ (tag S) ∧ objMem _ (tag T)
      simp only [marked,Set.mem_inter_iff])



theorem Strong.big_compl (h : Strong a.val) (S : Set (D)) : ¬ Big a Sᶜ ↔ Big a S :=
  h.at_cut (I:=Fin 2) (fun x _ z => ¬ objMem z (x 0) ↔ objMem z (x 1))
    (Form.iff (Form.neg (Form.member _ _)) (Form.member _ _)) ![tag Sᶜ,tag S]
    (fun i => by change ¬ objMem _ (tag Sᶜ) ↔ objMem _ (tag S); simp [marked])

noncomputable def Strong.ultra (h : Strong a.val) : Ultrafilter (D) :=
  Ultrafilter.ofComplNotMemIff
    { sets := {S | Big a S}
      univ_sets := h.big_univ
      sets_of_superset := by
        intro S T m w
        have r := h.big_inter_iff S T
        rw [Set.inter_eq_left.mpr w] at r
        exact (r.mp m).2
      inter_sets := fun {S T} u v => (h.big_inter_iff S T).mpr ⟨u,v⟩ } h.big_compl

theorem Strong.tail (h : Strong a.val) (i : D) : Set.Ioi i ∈ h.ultra := by
  have t : objMem (a.val (levels o i.val)) K → Big a (Set.Ioi i) :=
    h.at_cut (I:=Fin 2) (fun x _ z => objMem (x 0) z → objMem z (x 1))
      (Form.imp (Form.member _ _) (Form.member _ _)) ![levels o i.val,tag (Set.Ioi i)]
      (fun j m => marked.mpr (show i < j from level_lt.mp m))
  rw [h.below i.prop] at t
  exact t (level_lt.mpr i.prop)


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.tagBound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.marked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.big_compl
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.ultra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.tail
