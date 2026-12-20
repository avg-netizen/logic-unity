import LogicUnity.CrossRepo.JointPinsRankCompose

/-!
# Application distributes over composition of the right factors

A single first-order test on the three bounded graphs suffices.
The intermediate value must stay in the domain of the second graph.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

open Horizon AppRibbonCopy RealizeLaverLists

variable {ho : IsSuccPrelimit o}
local notation "H" => horizon ho
variable {a b c : (horizon ho).Arrow}

def MapsThrough (u v p q r : Space o) :=
  ∀ x, objMem x u → ∃ y z, read p x = y ∧ objMem y v ∧ read q y = z ∧ read r x = z

theorem Form.mapsThrough (u v p q r : I) :
    Form (o:=o) (J:=J) (fun x _ => MapsThrough (x u) (x v) (x p) (x q) (x r)) := by
  unfold MapsThrough
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  apply Form.exObj
  apply Form.conj (Form.value _ _ _)
  apply Form.conj (Form.member _ _)
  exact Form.conj (Form.value _ _ _) (Form.value _ _ _)

theorem Strong.right (h : Strong a.val) (b c : (H).Arrow) :
    Horizon.dot a (compose b c) = compose (Horizon.dot a b) (Horizon.dot a c) := by
  apply Subtype.ext
  funext x
  obtain ⟨i,t⟩ := Horizon.covers a x
  obtain ⟨p,d⟩ := code c i
  obtain ⟨q,e⟩ := code b (Horizon.index c i)
  obtain ⟨r,w⟩ := code (compose b c) i
  have m : MapsThrough ((H).point i) ((H).point (Horizon.index c i)) p q r := by
    intro y s
    have l : (H).inside (c.val y) ((H).point (Horizon.index c i)) := by
      rw [point_index]
      exact (Horizon.Logical.member c.prop.1 _ _).mp s
    exact ⟨_,_,d _ s,l,e _ l,w _ s⟩
  have m' : MapsThrough (a.val ((H).point i)) (a.val ((H).point (Horizon.index c i)))
      (a.val p) (a.val q) (a.val r) :=
    (h.form (Form.mapsThrough (0 : Fin 5) 1 2 3 4)
      ![(H).point i,(H).point (Horizon.index c i),p,q,r]).mp m
  rw [←point_index,←point_index] at m'
  obtain ⟨y,z,u,l,v,o'⟩ := m' x t
  have ey : (Horizon.dot a c).val x = y :=
    (represented a c i p d _ t).symm.trans u
  change (Horizon.dot a (compose b c)).val x =
    (Horizon.dot a b).val ((Horizon.dot a c).val x)
  rw [ey]
  exact (represented a (compose b c) _ _ w _ t).symm.trans
    (o'.trans (v.symm.trans (represented a b _ _ e _ l)))

theorem Strong.composed (u : Strong a.val) (v : Strong b.val) : Strong (compose a b).val :=
  fun p x => (v p x).trans (u p (b.val ∘ x))


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.mapsThrough
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Strong.composed
