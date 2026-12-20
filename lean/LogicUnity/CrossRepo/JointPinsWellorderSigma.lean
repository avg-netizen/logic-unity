import LogicUnity.CrossRepo.JointPinsWellorderBounded

/-!
# Existential second-order reflection at a rank

A matrix quantifies only over objects of V_o and may have arbitrary
subsets of V_o as free predicates. Close under conjunction and existential
quantification of a predicate. For reflection it suffices to pull truth
back. Negation of matrices gives full transfer for them.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

inductive SigmaOne {o : Ordinal.{u}} :
    {I J : Type} → ((I → Space o) → (J → Universe o) → Prop) → Prop where
  | matrix {I J : Type} {P : (I → Space o) → (J → Universe o) → Prop}
      (h : Form P) : SigmaOne P
  | conj {I J : Type} {P Q : (I → Space o) → (J → Universe o) → Prop}
      (h : SigmaOne P) (k : SigmaOne Q) : SigmaOne (fun x y => P x y ∧ Q x y)
  | exSet {I J : Type} {P : (I → Space o) → (J → Universe o) → Universe o → Prop}
      (h : SigmaOne (J := J ⊕ Unit) (fun x y => P x (y ∘ .inl) (y (.inr ())))) :
      SigmaOne (fun x y => ∃ a, P x y a)

variable {P : (I → Space o) → (J → Universe o) → Prop}

theorem SigmaOne.full (h : SigmaOne P) : FullForm P := by
  induction h with
  | matrix h => exact h.full
  | conj _ _ p q => exact p.conj q
  | exSet _ h => exact .exSet h

structure Reflection (o : Ordinal.{u}) where
  obj : Space o → Space o
  top : Universe o → Universe o
  down : ∀ {I J : Type} {P : (I → Space o) → (J → Universe o) → Prop},
    SigmaOne P → ∀ x y, P (obj ∘ x) (top ∘ y) → P x y

def Reflection.ofElementary (e : Elementary o) : Reflection o where
  obj := low e
  top := e
  down h x y := (h.full.transfer e x y).mpr

variable (r : Reflection o)

theorem Reflection.transfer (h : Form P) (x : I → Space o) (y : J → Universe o) :
    P x y ↔ P (r.obj ∘ x) (r.top ∘ y) :=
  ⟨fun t => Classical.byContradiction fun u => r.down (.matrix h.neg) x y u t, r.down (.matrix h) x y⟩

theorem Reflection.equivalent (h : SigmaOne P) (x : I → Space o) (y : J → Universe o) :
    P x y ↔ P (r.obj ∘ x) (r.top ∘ y) := by
  induction h with
  | matrix h => exact r.transfer h x y
  | conj _ _ p q => exact and_congr (p y) (q y)
  | exSet h ih =>
    refine ⟨?_, r.down (.exSet h) x y⟩
    rintro ⟨a,w⟩
    exact ⟨r.top a,(ih (Sum.elim y (fun _ => a))).mp w⟩

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.SigmaOne.full
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.ofElementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Reflection.equivalent
