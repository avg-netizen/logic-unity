import LogicUnity.CrossRepo.JointPinsWellorderMembership

/-!
# Formulas with variables restricted to V of the previous rank

The guard is “belongs to some set”. Every formula here is realized
by a first-order formula in the single binary membership relation.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}

def args (x : I → Space o) (y : J → Universe o) : I ⊕ J → Universe o := Sum.elim (up ∘ x) y

def FullForm (P : (I → Space o) → (J → Universe o) → Prop) : Prop :=
  ∃ φ : membership.Formula (I ⊕ J), ∀ x y, φ.Realize (args x y) ↔ P x y

namespace FullForm
variable {P Q : (I → Space o) → (J → Universe o) → Prop}

theorem transfer (h : FullForm P) (e : Elementary o) (x : I → Space o) (y : J → Universe o) :
    P x y ↔ P (low e ∘ x) (e ∘ y) := by
  obtain ⟨φ,h⟩ := h
  have t : e ∘ args x y = args (low e ∘ x) (e ∘ y) := by
    funext i
    cases i <;> rfl
  rw [←h,←h,←t]
  exact (e.map_formula φ (args x y)).symm

theorem congr (h : FullForm P) (w : ∀ x y, P x y ↔ Q x y) : FullForm Q := by
  obtain ⟨φ,h⟩ := h
  exact ⟨φ,fun x y => (h x y).trans (w x y)⟩

theorem conj (h : FullForm P) (k : FullForm Q) : FullForm (fun x y => P x y ∧ Q x y) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ ⊓ ψ,fun x y => Formula.realize_inf.trans (and_congr (h x y) (k x y))⟩

theorem imp (h : FullForm P) (k : FullForm Q) : FullForm (fun x y => P x y → Q x y) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ.imp ψ,fun x y => Formula.realize_imp.trans (imp_congr (h x y) (k x y))⟩

theorem iff (h : FullForm P) (k : FullForm Q) : FullForm (fun x y => P x y ↔ Q x y) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,k⟩ := k
  exact ⟨φ.iff ψ,fun x y => Formula.realize_iff.trans (iff_congr (h x y) (k x y))⟩

theorem neg (h : FullForm P) : FullForm (fun x y => ¬P x y) := by
  obtain ⟨φ,h⟩ := h
  exact ⟨φ.not,fun x y => Formula.realize_not.trans (not_congr (h x y))⟩

theorem disj (h : FullForm P) (k : FullForm Q) : FullForm (fun x y => P x y ∨ Q x y) :=
  (h.neg.imp k).congr fun _ _ => by tauto

def memAtom {α : Type} (i j : α) : membership.Formula α :=
  Relations.formula (L := membership) MembershipSymbol.member ![.var i,.var j]

theorem member (i j : I) : FullForm (o := o) (J := J) (fun x _ => objMem (x i) (x j)) :=
  ⟨memAtom (.inl i) (.inl j),fun _ _ => Iff.rfl⟩

theorem hold (a : J) (i : I) : FullForm (o := o) (fun x y => belongs (y a) (x i)) :=
  ⟨memAtom (.inl i) (.inr a),fun _ _ => Iff.rfl⟩

theorem eq (i j : I) : FullForm (o := o) (J := J) (fun x _ => x i = x j) := by
  let s : membership.Term (I ⊕ J) := .var (.inl i)
  let t : membership.Term (I ⊕ J) := .var (.inl j)
  refine ⟨s.equal t,fun x y => Formula.realize_equal.trans ?_⟩
  change up (x i) = up (x j) ↔ _
  exact ⟨fun d => Subtype.ext (congrArg (fun q : Universe o => q.val) d),congrArg up⟩

noncomputable def guard {α : Type} (i : α) : membership.Formula α :=
  (memAtom (.inl i) (.inr ())).iExs Unit

theorem guarded {α : Type} (i : α) (x : α → Universe o) :
    (guard i).Realize x ↔ ∃ a, up a = x i := by
  rw [guard,Formula.realize_iExs,←objects]
  exact ⟨fun ⟨y,h⟩ => ⟨y (),h⟩,fun ⟨y,h⟩ => ⟨fun _ => y,h⟩⟩

end FullForm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.guarded
