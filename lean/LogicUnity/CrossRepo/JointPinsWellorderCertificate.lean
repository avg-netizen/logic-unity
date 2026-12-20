import LogicUnity.CrossRepo.JointPinsWellorderClasses

/-!
# A single set witnessing closure of the five tests

An indexed family contains all first applications of the bounded
preservation operation and is closed under it. A candidate map must
preserve the basic predicates and every indexed predicate. This expresses
the whole countable list of requirements using one existential witness.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}
variable {ι : Type}

def derivative (R : (ι → Space o) → Prop) : BinaryTest o :=
  fun u => Relates (LocalGraph (u 0) (u 1)) R

def ContainsNext (T : Universe o) (R : (ι → Space o) → Prop) :=
  ∃ i, ∀ u, slice T i u ↔ derivative R u

def Certificate (L T G : Universe o) :=
  (∀ k, ContainsNext T (basic L k)) ∧
  (∀ i, ContainsNext T (slice T i)) ∧
  (∀ k, Relates (Acts G) (basic L k)) ∧
  (∀ i, Relates (Acts G) (slice T i))

theorem Family.next [Finite ι]
    {R : (I → Space o) → (J → Universe o) → (ι → Space o) → Prop}
    (h : Family R) (t : J) : Form (fun x y => ContainsNext (y t) (R x y)) := by
  unfold ContainsNext
  apply Form.exObj
  apply Form.allTuple
  apply Form.iff
  · exact (Family.slice _ _).at_vars id Sum.inr
  let r : I → ((I ⊕ Unit) ⊕ Fin 2) := Sum.inl ∘ Sum.inl
  have k : Family (fun x y => R (x ∘ r) y) :=
    Form.rename h (Sum.map r id) id
  exact k.bounded (.inr 0) (.inr 1)

theorem Form.certificate (l t g : J) :
    Form (I := I) (o := o) (fun _ y => Certificate (y l) (y t) (y g)) := by
  unfold Certificate
  apply Form.conj
  · apply Form.finite
    intro k
    exact (uniform_basic k l).next t
  apply Form.conj
  · apply Form.allObj
    exact (Family.slice t (Sum.inr ())).next t
  apply Form.conj
  · apply Form.finite
    intro k
    exact (uniform_basic k l).preserves g
  apply Form.allObj
  exact (Family.slice t (Sum.inr ())).preserves g

variable (ho : IsSuccPrelimit o)
variable {T G : Universe o} {R : (ι → Space o) → Prop}

theorem derivative_eq (R : (ι → Space o) → Prop) :
    derivative R = fun u => (horizon ho).Pass R (u 0) (u 1) :=
  funext fun _ => propext (pass_iff ..).symm

theorem Certificate.base (h : Certificate (hierarchy o) T G) (k : Kind) :
    ContainsNext T (fundamental ho k) ∧ Relates (Acts G) (fundamental ho k) := by
  rw [←basic_eq]
  exact ⟨h.1 k,h.2.2.1 k⟩

theorem Certificate.gives (h : Certificate (hierarchy o) T G) (t : (horizon ho).Test R) :
    ContainsNext T R ∧ Relates (Acts G) R := by
  induction t with
  | point => exact h.base ho .point
  | member => exact h.base ho .member
  | value => exact h.base ho .value
  | same => exact h.base ho .same
  | fixes => exact h.base ho .fixes
  | pass _ ih =>
    obtain ⟨i,t⟩ := ih.1
    have w := funext fun u => propext (t u)
    rw [derivative_eq ho] at w
    rw [←w]
    exact ⟨h.2.1 i,h.2.2.2 i⟩

theorem Certificate.logical (h : Certificate (hierarchy o) T G)
    {f : Space o → Space o} (c : Codes G f) : (horizon ho).Logical f :=
  fun t => (c.relates _).mp (h.gives ho t).2

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.certificate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Certificate.logical
