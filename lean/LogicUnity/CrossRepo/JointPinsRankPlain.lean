import LogicUnity.CrossRepo.JointPinsWellorderI1

/-!
# First-order definability over the lower rank alone

Interpret a matrix on V_o whose predicate parameters are themselves
first-order definable there. The result is first-order definable in
the language of membership on V_o.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

instance (priority := low) structureAtRank (o : Ordinal.{u}) :
    membership.Structure (Space o) where
  funMap f _ := Empty.elim f
  RelMap s x := match s with
    | .member => objMem (x 0) (x 1)

abbrev RankEmbedding (o : Ordinal.{u}) := Space o ↪ₑ[membership] Space o

def Plain (P : (I → Space o) → Prop) : Prop :=
  ∃ φ : membership.Formula I, ∀ x, φ.Realize x ↔ P x

namespace Plain
variable {P Q : (I → Space o) → Prop}

theorem transfer (h : Plain P) (e : RankEmbedding o) (x : I → Space o) :
    P x ↔ P (e ∘ x) := by
  obtain ⟨φ,h⟩ := h
  rw [←h,←h]
  exact (e.map_formula φ x).symm

theorem congr (h : Plain P) (w : ∀ x, P x ↔ Q x) : Plain Q := by
  obtain ⟨φ,h⟩ := h
  exact ⟨φ,fun x => (h x).trans (w x)⟩

theorem rename (h : Plain P) (r : I → J) : Plain (fun x => P (x ∘ r)) := by
  obtain ⟨φ,h⟩ := h
  exact ⟨φ.relabel r,fun x => (Formula.realize_relabel ..).trans (h _)⟩

theorem member (i j : I) : Plain (o := o) (fun x => objMem (x i) (x j)) :=
  ⟨FullForm.memAtom i j, fun _ => Iff.rfl⟩

theorem eq (i j : I) : Plain (o := o) (fun x => x i = x j) := by
  let s : membership.Term I := .var i
  let t : membership.Term I := .var j
  exact ⟨s.equal t, fun _ => Formula.realize_equal⟩

theorem conj (h : Plain P) (k : Plain Q) : Plain (fun x => P x ∧ Q x) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ ⊓ ψ,fun x => Formula.realize_inf.trans (and_congr (h x) (k x))⟩

theorem imp (h : Plain P) (k : Plain Q) : Plain (fun x => P x → Q x) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ.imp ψ,fun x => Formula.realize_imp.trans (imp_congr (h x) (k x))⟩

theorem iff (h : Plain P) (k : Plain Q) : Plain (fun x => P x ↔ Q x) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ.iff ψ,fun x => Formula.realize_iff.trans (iff_congr (h x) (k x))⟩

theorem neg (h : Plain P) : Plain (fun x => ¬P x) := by
  obtain ⟨φ,h⟩ := h
  exact ⟨φ.not,fun x => Formula.realize_not.trans (not_congr (h x))⟩

theorem disj (h : Plain P) (k : Plain Q) : Plain (fun x => P x ∨ Q x) :=
  (h.neg.imp k).congr fun _ => by tauto

theorem allObj {P : (I → Space o) → Space o → Prop}
    (h : Plain (I := I ⊕ Unit) (fun x => P (x ∘ .inl) (x (.inr ())))) :
    Plain (fun x => ∀ a, P x a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨φ.iAlls Unit,fun x => ?_⟩
  rw [Formula.realize_iAlls]
  exact ⟨fun t a => (h (Sum.elim x (fun _ => a))).mp (t _),fun t u => (h _).mpr (t (u ()))⟩

theorem exObj {P : (I → Space o) → Space o → Prop}
    (h : Plain (I := I ⊕ Unit) (fun x => P (x ∘ .inl) (x (.inr ())))) :
    Plain (fun x => ∃ a, P x a) :=
  (allObj (P := fun x a => ¬P x a) h.neg).neg.congr fun _ => by simp

variable {ι : Type} [Finite ι]

theorem allTuple {P : (I → Space o) → (ι → Space o) → Prop}
    (h : Plain (I := I ⊕ ι) (fun x => P (x ∘ .inl) (x ∘ .inr))) :
    Plain (fun x => ∀ a, P x a) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨φ.iAlls ι,fun x => ?_⟩
  rw [Formula.realize_iAlls]
  exact forall_congr' fun a => h (Sum.elim x a)

theorem finite {P : (I → Space o) → ι → Prop}
    (h : ∀ i, Plain (fun x => P x i)) : Plain (fun x => ∀ i, P x i) := by
  choose φ h using h
  refine ⟨Formula.iInf φ,fun x => ?_⟩
  rw [Formula.realize_iInf]
  exact forall_congr' (fun i => h i x)

end Plain

def Named (A : Universe o) := Plain (fun x : Unit → Space o => belongs A (x ()))

theorem Form.plain {P : (I → Space o) → (J → Universe o) → Prop}
    (h : Form P) (y : J → Universe o) (k : ∀ j, Named (y j)) :
    Plain (fun x => P x y) := by
  induction h with
  | member i j => exact .member i j
  | eq i j => exact .eq i j
  | hold a i => exact Plain.rename (k a) (fun _ => i)
  | congr _ w ih => exact (ih y k).congr fun x => w x y
  | conj _ _ p q => exact (p y k).conj (q y k)
  | imp _ _ p q => exact (p y k).imp (q y k)
  | iff _ _ p q => exact (p y k).iff (q y k)
  | neg _ p => exact (p y k).neg
  | disj _ _ p q => exact (p y k).disj (q y k)
  | allObj _ p => exact .allObj (p y k)
  | exObj _ p => exact .exObj (p y k)
  | allTuple _ p => exact .allTuple (p y k)
  | finite _ p => exact .finite (fun i => p i y k)
  | rename _ r s p => exact (p (y ∘ s) (fun j => k (s j))).rename r

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Plain.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.Form.plain
