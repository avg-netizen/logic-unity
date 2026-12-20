import LogicUnity.CrossRepo.JointPinsRankFusion

/-!
# Finite tests with fixed parameters and varying levels

The parameter of a test is either an object in the source or a point
of an index set P. The same formula can be read at a sample of source
levels or at the specified target levels with the parameters moved.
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

universe v w
variable {P : Type v} {Ω : Type w}

structure Frame (o : Ordinal.{u}) (P : Type v) where
  I : Type
  fin : Finite I
  arg : I → Space o ⊕ P
  test : (I → Space o) → (Unit → Universe o) → Prop
  legal : Form test

attribute [instance] Frame.fin

namespace Frame
def Holds (c : Frame o P) (f : Space o → Space o) (x : P → Space o) :=
  c.test (Sum.elim f x ∘ c.arg) (fun _ => hierarchy o)

def join (c d : Frame o P) : Frame o P where
  I := c.I ⊕ d.I
  fin := inferInstance
  arg := Sum.elim c.arg d.arg
  test x L := c.test (x ∘ .inl) L ∧ d.test (x ∘ .inr) L
  legal := Form.conj (c.legal.rename Sum.inl id) (d.legal.rename Sum.inr id)

def invert (c : Frame o P) : Frame o P where
  I := c.I
  fin := inferInstance
  arg := c.arg
  test x L := ¬c.test x L
  legal := c.legal.neg

theorem holds_join (c d : Frame o P) (f : Space o → Space o) (x : P → Space o) :
    (join c d).Holds f x ↔ c.Holds f x ∧ d.Holds f x := Iff.rfl

theorem holds_invert (c : Frame o P) (f : Space o → Space o) (x : P → Space o) :
    c.invert.Holds f x ↔ ¬c.Holds f x := Iff.rfl

noncomputable def bindArg (b : Bool) (r x : Space o) : Space o := if b then read r x else x

def Check (c : Frame o P) (x : c.I → Space o) (L : Unit → Universe o) (r : Space o) :=
  c.test (fun i => bindArg (c.arg i).isRight r (x i)) L

theorem checked (c : Frame o P) (f : Space o → Space o) (t : P → Space o) (r : Space o) :
    c.Check (Sum.elim f t ∘ c.arg) (fun _ => hierarchy o) r ↔
      c.Holds f (read r ∘ t) := by
  unfold Check Holds
  have e : (fun i => bindArg (c.arg i).isRight r ((Sum.elim f t ∘ c.arg) i)) =
      Sum.elim f (read r ∘ t) ∘ c.arg := by
    funext i
    simp only [Function.comp_apply]
    cases c.arg i <;> rfl
  rw [e]

theorem check_form (c : Frame o P) (k : c.I → I) (r : I) :
    Form (o:=o) (fun v L => c.Check (v ∘ k) L (v r)) := by
  have h : Form (o:=o) (fun v L => ∀ q : c.I → Space o,
      (∀ i, bindArg (c.arg i).isRight (v r) (v (k i)) = q i) → c.test q L) := by
    apply Form.allTuple
    apply Form.imp _ (c.legal.rename Sum.inr id)
    apply Form.finite
    intro i
    cases (c.arg i).isRight
    · exact Form.eq _ _
    exact Form.value _ _ _
  refine h.congr fun v L => ⟨fun t => t _ (fun _ => rfl),?_⟩
  intro t q e
  rw [←funext e]
  exact t

end Frame


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.holds_join
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.holds_invert
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.checked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Frame.check_form
