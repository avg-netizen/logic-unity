import LogicUnity.CrossRepo.JointPinsWellorderForm

/-!
# Quantifiers on objects and sets of objects
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

namespace FullForm

def moveObj : ((I ⊕ Unit) ⊕ J) → (I ⊕ J) ⊕ Unit
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr _) => .inr ()
  | .inr j => .inl (.inr j)

def moveSet : (I ⊕ (J ⊕ Unit)) → (I ⊕ J) ⊕ Unit
  | .inl i => .inl (.inl i)
  | .inr (.inl j) => .inl (.inr j)
  | .inr (.inr _) => .inr ()

theorem obj_args (x : I → Space o) (y : J → Universe o) (a : Space o) (t : Unit → Universe o)
    (h : up a = t ()) :
    Sum.elim (args x y) t ∘ moveObj = args (Sum.elim x (fun _ => a)) y := by
  funext i
  rcases i with (i|_)|j
  · rfl
  · exact h.symm
  · rfl

theorem set_args (x : I → Space o) (y : J → Universe o) (t : Unit → Universe o) :
    Sum.elim (args x y) t ∘ moveSet = args x (Sum.elim y t) := by
  funext i
  rcases i with i|j|_ <;> rfl

theorem allObj {P : (I → Space o) → (J → Universe o) → Space o → Prop}
    (h : FullForm (I := I ⊕ Unit) (fun x y => P (x ∘ .inl) y (x (.inr ())))) :
    FullForm (fun x y => ∀ a, P x y a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨((guard (.inr ())).imp (φ.relabel moveObj)).iAlls Unit,fun x y => ?_⟩
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_imp,guarded,Formula.realize_relabel]
  constructor
  · intro w a
    have t := w (fun _ => up a) ⟨a,rfl⟩
    rw [obj_args x y a _ rfl] at t
    exact (h _ y).mp t
  rintro w t ⟨a,ha⟩
  rw [obj_args x y a t ha]
  exact (h _ y).mpr (w a)

theorem exObj {P : (I → Space o) → (J → Universe o) → Space o → Prop}
    (h : FullForm (I := I ⊕ Unit) (fun x y => P (x ∘ .inl) y (x (.inr ())))) :
    FullForm (fun x y => ∃ a, P x y a) :=
  (allObj (P := fun x y a => ¬P x y a) h.neg).neg.congr fun _ _ => by simp

theorem exSet {P : (I → Space o) → (J → Universe o) → Universe o → Prop}
    (h : FullForm (J := J ⊕ Unit) (fun x y => P x (y ∘ .inl) (y (.inr ())))) :
    FullForm (fun x y => ∃ a, P x y a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨(φ.relabel moveSet |>.iExs Unit),fun x y => ?_⟩
  rw [Formula.realize_iExs]
  simp only [Formula.realize_relabel,set_args,h]
  exact ⟨fun ⟨t,w⟩ => ⟨t (),w⟩,fun ⟨t,w⟩ => ⟨fun _ => t,w⟩⟩

end FullForm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.allObj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.exObj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.exSet
