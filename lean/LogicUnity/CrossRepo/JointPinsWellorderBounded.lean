import LogicUnity.CrossRepo.JointPinsWellorderTuple

/-!
# Matrices with no class quantifiers

The variables named by I range over V_o. The variables named by J are
subsets of V_o, used only as free predicates. Quantification is over
objects or finite tuples of objects. Every matrix compiles to a pure
membership formula one level higher.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

inductive Form {o : Ordinal.{u}} :
    {I J : Type} → ((I → Space o) → (J → Universe o) → Prop) → Prop where
  | member {I J : Type} (i j : I) : Form (J := J) (fun x _ => objMem (x i) (x j))
  | eq {I J : Type} (i j : I) : Form (J := J) (fun x _ => x i = x j)
  | hold {I J : Type} (a : J) (i : I) : Form (fun x y => belongs (y a) (x i))
  | congr {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) (w : ∀ x y, P x y ↔ Q x y) : Form Q
  | conj {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) (k : Form Q) : Form (fun x y => P x y ∧ Q x y)
  | imp {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) (k : Form Q) : Form (fun x y => P x y → Q x y)
  | iff {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) (k : Form Q) : Form (fun x y => P x y ↔ Q x y)
  | neg {I J : Type} {P : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) : Form (fun x y => ¬ P x y)
  | disj {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) (k : Form Q) : Form (fun x y => P x y ∨ Q x y)
  | allObj {I J : Type} {P : (I → Space o) → (J → Universe o) → Space o → Prop}
      (h : Form (I := I ⊕ Unit) (fun x y => P (x ∘ .inl) y (x (.inr ())))) :
      Form (fun x y => ∀ a, P x y a)
  | exObj {I J : Type} {P : (I → Space o) → (J → Universe o) → Space o → Prop}
      (h : Form (I := I ⊕ Unit) (fun x y => P (x ∘ .inl) y (x (.inr ())))) :
      Form (fun x y => ∃ a, P x y a)
  | allTuple {I J ι : Type} [Finite ι]
      {P : (I → Space o) → (J → Universe o) → (ι → Space o) → Prop}
      (h : Form (I := I ⊕ ι) (fun x y => P (x ∘ .inl) y (x ∘ .inr))) :
      Form (fun x y => ∀ a, P x y a)
  | finite {I J ι : Type} [Finite ι]
      {P : (I → Space o) → (J → Universe o) → ι → Prop}
      (h : ∀ i, Form (fun x y => P x y i)) :
      Form (fun x y => ∀ i, P x y i)
  | rename {I J : Type} {P : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) {I' J' : Type} (r : I → I') (s : J → J') :
      Form (fun x y => P (x ∘ r) (y ∘ s))

variable {P : (I → Space o) → (J → Universe o) → Prop}

theorem Form.full (h : Form P) : FullForm P := by
  induction h with
  | member i j => exact .member i j
  | eq i j => exact .eq i j
  | hold a i => exact .hold a i
  | congr _ w ih => exact ih.congr w
  | conj _ _ p q => exact p.conj q
  | imp _ _ p q => exact p.imp q
  | iff _ _ p q => exact p.iff q
  | neg _ p => exact p.neg
  | disj _ _ p q => exact p.disj q
  | allObj _ p => exact .allObj p
  | exObj _ p => exact .exObj p
  | allTuple _ p => exact .allTuple p
  | finite _ p => exact .finite p
  | rename _ r s p => exact p.rename r s

theorem Form.transfer (h : Form P) (e : Elementary o) (x : I → Space o) (y : J → Universe o) :
    P x y ↔ P (low e ∘ x) (e ∘ y) :=
  h.full.transfer e x y

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.transfer
