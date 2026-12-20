import LogicUnity.CrossRepo.JointPinsWellorderPair

/-!
# Preservation of a relation and its bounded version
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}
variable {ι : Type}

def Relates (B : Space o → Space o → Prop) (R : (ι → Space o) → Prop) :=
  ∀ u v, (∀ t, B (u t) (v t)) → (R u ↔ R v)

def LocalGraph (d a x y : Space o) := objMem x d ∧ read a x = y

theorem pass_iff (ho : IsSuccPrelimit o) (R : (ι → Space o) → Prop) (d a : Space o) :
    (horizon ho).Pass R d a ↔ Relates (LocalGraph d a) R := by
  constructor
  · intro h u v t
    have w : v = read a ∘ u := funext fun i => (t i).2.symm
    rw [w]
    exact h u (fun i => (t i).1)
  exact fun h u t => h u _ (fun i => ⟨t i,rfl⟩)

def Codes (G : Universe o) (f : Space o → Space o) :=
  ∀ x y, Acts G x y ↔ f x = y

theorem Codes.relates {G : Universe o} {f : Space o → Space o} (h : Codes G f)
    (R : (ι → Space o) → Prop) :
    Relates (Acts G) R ↔ ∀ u, R u ↔ R (f ∘ u) := by
  constructor
  · exact fun t u => t u _ (fun i => (h _ _).mpr rfl)
  intro t u v w
  have e : f ∘ u = v := funext fun i => (h _ _).mp (w i)
  exact e ▸ t u

variable [Finite ι]

def Family (R : (I → Space o) → (J → Universe o) → (ι → Space o) → Prop) :=
  Form (I := I ⊕ ι) (fun x y => R (x ∘ .inl) y (x ∘ .inr))

variable {R : (I → Space o) → (J → Universe o) → (ι → Space o) → Prop}

omit [Finite ι] in
theorem Family.at_vars (h : Family R) {I' : Type} (r : I → I') (s : ι → I') :
    Form (fun x y => R (x ∘ r) y (x ∘ s)) :=
  Form.rename h (Sum.elim r s) id

theorem Family.preserves (h : Family R) (a : J) :
    Form (fun x y => Relates (Acts (y a)) (R x y)) := by
  unfold Relates
  apply Form.allTuple
  apply Form.allTuple
  apply Form.imp
  · apply Form.finite
    intro t
    exact Form.acts _ _ _
  exact Form.iff (h.at_vars (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
    (h.at_vars (Sum.inl ∘ Sum.inl) Sum.inr)

theorem Family.bounded (h : Family R) (d a : I) :
    Form (fun x y => Relates (LocalGraph (x d) (x a)) (R x y)) := by
  unfold Relates
  apply Form.allTuple
  apply Form.allTuple
  apply Form.imp
  · apply Form.finite
    intro t
    exact Form.conj (Form.member _ _) (Form.value _ _ _)
  exact Form.iff (h.at_vars (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
    (h.at_vars (Sum.inl ∘ Sum.inl) Sum.inr)

theorem Family.pass (h : Family R) (ho : IsSuccPrelimit o) (d a : I) :
    Form (fun x y => (horizon ho).Pass (R x y) (x d) (x a)) :=
  (h.bounded d a).congr fun _ _ => (pass_iff ..).symm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.pass_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Codes.relates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Family.preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Family.pass
