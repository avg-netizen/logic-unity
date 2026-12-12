import LogicUnity.Lanes.AstraC4.ThreeComponentCore
import Mathlib.Order.Extension.Linear

/-! Order an unordered partition into three actual support classes.
The order is taken in matrix application direction (column to row);
neither the matrix interpretation nor its distinguished entry moves. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

private theorem class_symm {I : MatrixInterp 4} {i j : Fin 4} (h : InClass I i j) :
    InClass I j i := ⟨h.2,h.1⟩

private theorem class_trans {I : MatrixInterp 4} {i j k : Fin 4}
    (h : InClass I i j) (v : InClass I j k) : InClass I i k :=
  ⟨returns_trans I v.1 h.1, returns_trans I h.2 v.2⟩

private theorem class_refl (I : MatrixInterp 4) (i : Fin 4) : InClass I i i :=
  ⟨returns_refl I i,returns_refl I i⟩

private theorem finite_three_extension (R : Fin 3 → Fin 3 → Prop)
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (anti : ∀ i j, R i j → R j i → i=j) :
    ∃ e : Fin 3 ≃ Fin 3, ∀ i j, R i j → (e.symm i).val ≤ (e.symm j).val := by
  letI : PartialOrder (Fin 3) := {
    le := R
    lt := fun a b => R a b ∧ ¬ R b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := refl
    le_trans := trans
    le_antisymm := anti }
  letI : Fintype (LinearExtension (Fin 3)) := inferInstanceAs (Fintype (Fin 3))
  let e := Fintype.orderIsoFinOfCardEq (LinearExtension (Fin 3)) (k:=3)
    (by change Fintype.card (Fin 3)=3; simp)
  refine ⟨e.toEquiv,fun i j h=>?_⟩
  have h' : toLinearExtension (α:=Fin 3) i ≤ toLinearExtension (α:=Fin 3) j :=
    (toLinearExtension (α:=Fin 3)).monotone h
  change (e.symm (toLinearExtension (α:=Fin 3) i)).val ≤
    (e.symm (toLinearExtension (α:=Fin 3) j)).val
  apply e.le_iff_le.mp
  simpa only [e.apply_symm_apply] using h' 

/-- Any three distinct actual classes covering the four coordinates
admit an application-order decomposition, with their original
embeddings at the corresponding three positions. -/
theorem order_actual_three_components (I : MatrixInterp 4)
    (size : Fin 3 → ℕ) (blocks : ∀ k, Fin (size k) ↪ Fin 4)
    (rep : Fin 3 → Fin 4)
    (cover : ∀ i, ∃ k, InClass I (rep k) i)
    (distinct : ∀ k l, InClass I (rep k) (rep l) → k=l)
    (exactBlocks : ∀ k i, InClass I (rep k) i ↔ i∈Set.range (blocks k)) :
    ∃ e : Fin 3 ≃ Fin 3,
      Nonempty (ThreeComponentOrder I (blocks (e 0)) (blocks (e 1)) (blocks (e 2))) := by
  classical
  let R (i j : Fin 3) := returnsTo I (rep j) (rep i)
  obtain ⟨e,order⟩ := finite_three_extension R
    (fun i=>returns_refl I (rep i))
    (fun i j k hij hjk=>returns_trans I hjk hij)
    (fun i j hij hji=>distinct i j ⟨hij,hji⟩)
  let label (i : Fin 4) := Classical.choose (cover i)
  have good (i : Fin 4) : InClass I (rep (label i)) i := Classical.choose_spec (cover i)
  have iffLabel (i : Fin 4) (k : Fin 3) :
      label i=k ↔ i∈Set.range (blocks k) := by
    rw [←exactBlocks]
    exact ⟨fun h=>h ▸ good i,
      fun h=>distinct _ _ (class_trans (good i) (class_symm h))⟩
  let level (i : Fin 4) := e.symm (label i)
  have fibers (i : Fin 4) (k : Fin 3) :
      level i=k ↔ i∈Set.range (blocks (e k)) :=
    (e.symm_apply_eq).trans (iffLabel i (e k))
  refine ⟨e,⟨⟨level,fun i=>fibers i 0,fun i=>fibers i 1,fun i=>fibers i 2,?_⟩⟩⟩
  intro a ha i j lt
  by_contra nz
  have reach := leading_supported I ha i j nz
  have rel : R (label j) (label i) :=
    returns_trans I (returns_trans I (good i).2 reach) (good j).1
  exact (not_le_of_gt lt) (order _ _ rel)

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.order_actual_three_components
