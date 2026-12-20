import LogicUnity.CrossRepo.JointPinsRankFilter

/-!
# Normality of the derived ultrafilter

Code the family of sets as a bounded graph and transport the defining
implication for the diagonal intersection. Below the critical level,
the arguments of the graph remain fixed.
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

theorem tag_graph (H : D → Set (D)) : ∃ c, ∀ i : D, read c (levels o i.val) = tag (H i) := by
  classical
  let e := fun i : D => levels o i.val
  have w : Function.Injective e :=
    fun i j t => Subtype.ext ((levels o).injective t)
  let h := Function.extend e H (fun _ => Set.univ)
  let j : Set.Iio o := ⟨succ (κ).val,ho.succ_lt (κ).prop⟩
  obtain ⟨c,r⟩ := graph_code ho κ j (fun x => tag (h x))
    (fun x _ => rank_lt.mpr ((tagBound _).trans_lt (lt_succ _)))
  refine ⟨c,fun i => ?_⟩
  rw [r _ (level_lt.mpr i.prop)]
  exact congrArg tag (w.extend_apply _ _ i)

def ReadsEarlier (l : Universe o) (c z : Space o) :=
  ∀ x, belongs l x → objMem x z → objMem z (read c x)

theorem Form.readsEarlier (l : J) (c z : I) :
    Form (o:=o) (fun v t => ReadsEarlier (t l) (v c) (v z)) := by
  unfold ReadsEarlier
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  have m {I J : Type} (c x z : I) :
      Form (o:=o) (J:=J) (fun v _ => objMem (v z) (read (v c) (v x))) := by
    have r : Form (o:=o) (J:=J)
        (fun v _ => ∃ y, read (v c) (v x) = y ∧ objMem (v z) y) := by
      apply Form.exObj
      exact Form.conj (Form.value _ _ _) (Form.member _ _)
    exact r.congr (fun _ _ => by simp)
  exact m _ _ _

theorem Strong.diag (h : Strong a.val) (H : D → Set (D)) (b : ∀ i, H i ∈ h.ultra) :
    {z | ∀ i < z, z ∈ H i} ∈ h.ultra := by
  obtain ⟨c,w⟩ := tag_graph H
  let S := {z | ∀ i < z, z ∈ H i}
  have t : ReadsEarlier (hierarchy o) (a.val c) K → Big a S :=
    h.at_cut (I:=Fin 2) (fun v l z => ReadsEarlier l (v 0) z → objMem z (v 1))
      (Form.imp (Form.readsEarlier _ _ _) (Form.member _ _)) ![c,tag S] (by
        intro j m
        apply (marked (S:=S) (i:=j)).mpr
        intro i l
        have r : objMem (levels o j.val) (read c (levels o i.val)) :=
          m _ (in_hierarchy.mpr ⟨_,rfl⟩) (level_lt.mpr l)
        rw [w] at r
        exact marked.mp r)
  apply t
  intro x u l
  obtain ⟨i,rfl⟩ := in_hierarchy.mp u
  let z : D := ⟨i,level_lt.mp l⟩
  have e : read (a.val c) (a.val (levels o z.val)) = a.val (read c (levels o z.val)) :=
    Horizon.Logical.value a.prop.1 _ _
  rw [h.below z.prop,w z] at e
  change objMem K (read (a.val c) (levels o z.val))
  rw [e]
  exact b z


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.tag_graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.readsEarlier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.diag
