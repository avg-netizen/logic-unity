import LogicUnity.CrossRepo.JointPinsWellorderWitness

/-!
# Expressing application to the same arrow as a membership formula

Represent maps by their graphs at the top level. The self-application
equation tests all bounded graph codes at all levels. For an elementary
embedding the target graph is the image of its restriction graph.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

def OnLevel (G : Universe o) (i a : Space o) :=
  ∀ x, objMem x i → ∀ y, read a x = y → Acts G x y

def SelfAction (L D G : Universe o) :=
  ∀ i a, belongs L i → OnLevel D i a →
    ∀ j b, Acts D i j → Acts D a b → OnLevel G j b

def MovedLevel (L D : Universe o) :=
  ∃ i, belongs L i ∧ ¬ Acts D i i

theorem Form.onLevel (g : J) (i a : I) :
    Form (o := o) (fun x y => OnLevel (y g) (x i) (x a)) := by
  unfold OnLevel
  apply Form.allObj
  apply Form.imp (Form.member _ _)
  apply Form.allObj
  exact Form.imp (Form.value _ _ _) (Form.acts _ _ _)

theorem Form.selfAction (l d g : J) :
    Form (o := o) (I := I) (fun _ y => SelfAction (y l) (y d) (y g)) := by
  unfold SelfAction
  apply Form.allObj
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.onLevel _ _ _)
  apply Form.allObj
  apply Form.allObj
  exact Form.imp (Form.acts _ _ _) (Form.imp (Form.acts _ _ _) (Form.onLevel _ _ _))

theorem Form.movedLevel (l d : J) :
    Form (o := o) (I := I) (fun _ y => MovedLevel (y l) (y d)) := by
  unfold MovedLevel
  apply Form.exObj
  exact Form.conj (Form.hold _ _) (Form.neg (Form.acts _ _ _))

variable (ho : IsSuccPrelimit o) {G D : Universe o} {f : Space o → Space o}

theorem Codes.onLevel (c : Codes G f) (i : Set.Iio o) (a : Space o) :
    OnLevel G (levels o i) a ↔ (horizon ho).Represents i a f := by
  constructor
  · intro h x t
    exact ((c _ _).mp (h x t _ rfl)).symm
  intro h x t y e
  exact (c _ _).mpr ((h x t).symm.trans e)

theorem Codes.moved (c : Codes G f) :
    MovedLevel (hierarchy o) G ↔ (horizon ho).Moves f := by
  constructor
  · rintro ⟨i,l,t⟩
    obtain ⟨j,rfl⟩ := in_hierarchy.mp l
    exact ⟨j, fun h => t ((c _ _).mpr h)⟩
  rintro ⟨i,t⟩
  exact ⟨_, in_hierarchy.mpr ⟨i,rfl⟩, fun h => t ((c _ _).mp h)⟩

open Horizon

theorem SelfAction.product {g : (horizon ho).Arrow} (d : Codes D g.val) (c : Codes G f)
    (t : SelfAction (hierarchy o) D G) : Product g g f := by
  intro i a v
  apply (c.onLevel ho _ _).mp
  exact t _ _ (in_hierarchy.mpr ⟨i,rfl⟩) ((d.onLevel ho _ _).mpr v) _ _
    ((d _ _).mpr (point_index g i).symm) ((d _ _).mpr rfl)

theorem Reflection.self_image (e : Reflection o) (c : Codes G e.obj) :
    SelfAction (hierarchy o) G (e.top G) := by
  intro i a _ t j b h k
  rw [←(c _ _).mp h, ←(c _ _).mp k]
  exact (e.transfer (Form.onLevel () (0 : Fin 2) 1) ![i,a] (fun _ => G)).mp t

theorem self_image (e : Elementary o) (c : Codes G (low e)) :
    SelfAction (hierarchy o) G (e G) := (Reflection.ofElementary e).self_image c

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.selfAction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Codes.moved
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.SelfAction.product
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.self_image
