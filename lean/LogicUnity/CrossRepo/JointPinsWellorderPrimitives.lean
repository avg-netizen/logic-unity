import LogicUnity.CrossRepo.JointPinsWellorderRelates

/-!
# Five basic relations of the bounded graph language
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

inductive Kind : Type where
  | point
  | member
  | value
  | same
  | fixes
  deriving DecidableEq,Fintype

abbrev Kind.arity : Kind → ℕ
  | .point => 1
  | .member => 2
  | .value => 3
  | .same => 3
  | .fixes => 2

def basic (L : Universe o) : (k : Kind) → (Fin k.arity → Space o) → Prop
  | .point, u => belongs L (u 0)
  | .member, u => objMem (u 0) (u 1)
  | .value, u => read (u 0) (u 1) = u 2
  | .same, u => ∀ x, objMem x (u 0) → read (u 1) x = read (u 2) x
  | .fixes, u => ∀ x, belongs L x → objMem x (u 0) → read (u 1) x = x

variable (ho : IsSuccPrelimit o)

def fundamental : (k : Kind) → (Fin k.arity → Space o) → Prop
  | .point, u => ∃ i, (horizon ho).point i = u 0
  | .member, u => (horizon ho).inside (u 0) (u 1)
  | .value, u => (horizon ho).eval (u 0) (u 1) = u 2
  | .same, u => (horizon ho).Same (u 0) (u 1) (u 2)
  | .fixes, u => (horizon ho).Fixes (u 0) (u 1)

theorem fundamental_test (k : Kind) : (horizon ho).Test (fundamental ho k) := by
  cases k with
  | point => exact .point
  | member => exact .member
  | value => exact .value
  | same => exact .same
  | fixes => exact .fixes

theorem basic_eq (k : Kind) : basic (hierarchy o) k = fundamental ho k := by
  cases k with
  | point => exact funext fun _ => propext in_hierarchy
  | member => rfl
  | value => rfl
  | same => rfl
  | fixes =>
    funext u
    apply propext
    simp only [basic,in_hierarchy]
    rfl

theorem Form.agree (a b i : I) :
    Form (o := o) (J := J) (fun x _ => read (x a) (x i) = read (x b) (x i)) := by
  have h : Form (o := o) (J := J)
      (fun x _ => ∃ y, read (x a) (x i) = y ∧ read (x b) (x i) = y) := by
    apply Form.exObj
    exact Form.conj (Form.value _ _ _) (Form.value _ _ _)
  exact h.congr fun _ _ => by simp [eq_comm]

variable {ι : Type}

def Uniform (S : Universe o → (ι → Space o) → Prop) :=
  ∀ {I J : Type} (a : J), Family (I := I) (fun _ y => S (y a))

theorem uniform_basic (k : Kind) : Uniform (o := o) (fun L => basic L k) := by
  intro I J a
  unfold Family
  cases k with
  | point => exact Form.hold _ _
  | member => exact Form.member _ _
  | value => exact Form.value _ _ _
  | same =>
    simp only [basic]
    apply Form.allObj
    exact Form.imp (Form.member _ _) (Form.agree _ _ _)
  | fixes =>
    simp only [basic]
    apply Form.allObj
    exact Form.imp (Form.hold _ _) (Form.imp (Form.member _ _) (Form.value _ _ _))

def Visible (R : (ι → Space o) → Prop) :=
  ∃ S, Uniform S ∧ S (hierarchy o) = R

theorem fundamental_visible (k : Kind) : Visible (fundamental ho k) :=
  ⟨fun L => basic L k,uniform_basic k,basic_eq ho k⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.fundamental_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.uniform_basic
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.fundamental_visible
