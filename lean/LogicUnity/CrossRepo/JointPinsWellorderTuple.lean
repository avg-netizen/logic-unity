import LogicUnity.CrossRepo.JointPinsWellorderQuantifier

/-!
# Quantification of arbitrary finite tuples of objects
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

variable {I J : Type}
variable {ι : Type} [Finite ι]

namespace FullForm

theorem finite {P : (I → Space o) → (J → Universe o) → ι → Prop}
    (h : ∀ i, FullForm (fun x y => P x y i)) :
    FullForm (fun x y => ∀ i, P x y i) := by
  choose φ h using h
  refine ⟨Formula.iInf φ,fun x y => ?_⟩
  rw [Formula.realize_iInf]
  exact forall_congr' (fun i => h i x y)

def moveTuple : ((I ⊕ ι) ⊕ J) → (I ⊕ J) ⊕ ι
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr t) => .inr t
  | .inr j => .inl (.inr j)

omit [Finite ι] in
theorem tuple_args (x : I → Space o) (y : J → Universe o) (a : ι → Space o) (t : ι → Universe o)
    (h : ∀ i, up (a i) = t i) :
    Sum.elim (args x y) t ∘ moveTuple = args (Sum.elim x a) y := by
  funext i
  rcases i with (i|v)|j
  · rfl
  · exact (h v).symm
  · rfl

theorem allTuple {P : (I → Space o) → (J → Universe o) → (ι → Space o) → Prop}
    (h : FullForm (I := I ⊕ ι) (fun x y => P (x ∘ .inl) y (x ∘ .inr))) :
    FullForm (fun x y => ∀ a, P x y a) := by
  obtain ⟨φ,h⟩ := h
  let g : membership.Formula ((I ⊕ J) ⊕ ι) := Formula.iInf (fun i => guard (.inr i))
  refine ⟨(g.imp (φ.relabel moveTuple)).iAlls ι,fun x y => ?_⟩
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_imp,g,Formula.realize_iInf,guarded,Formula.realize_relabel,
    Sum.elim_inr]
  constructor
  · intro w a
    have t := w (up ∘ a) (fun i => ⟨_,rfl⟩)
    rw [tuple_args x y a (up ∘ a) (fun _ => rfl)] at t
    exact (h _ y).mp t
  intro w t u
  choose a ha using u
  rw [tuple_args x y a t ha]
  exact (h _ y).mpr (w a)

theorem rename {P : (I → Space o) → (J → Universe o) → Prop}
    (h : FullForm P) {I' J' : Type} (r : I → I') (s : J → J') :
    FullForm (fun x y => P (x ∘ r) (y ∘ s)) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨φ.relabel (Sum.map r s),fun x y => ?_⟩
  rw [Formula.realize_relabel]
  have t : args x y ∘ Sum.map r s = args (x ∘ r) (y ∘ s) := by
    funext i
    cases i <;> rfl
  rw [t,h]

end FullForm

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.allTuple
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.FullForm.rename
