import LogicUnity.CrossRepo.ReflectionSmallHull
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-! The small-hull engine with a different finite input type for each
operation. Direct typed assignments avoid lossy tuple decoders. -/
namespace LogicUnity.CrossRepo.ReflectionSmallHull

open Cardinal Set

universe u v

variable {Ω : Type u} [LinearOrder Ω] {Op : Type u} {Arg : Op → Type v}
  [∀ k, Fintype (Arg k)]

private noncomputable def byList (F : ∀ k, (Arg k → Ω) → Finset Ω) (k : Op) (L : List Ω) :
    Finset Ω := by
  classical
  exact if e : L.length = Fintype.card (Arg k) then
    F k (fun i => L.get (Fin.cast e.symm (Fintype.equivFin (Arg k) i))) else ∅

theorem exists_typed_hull (F : ∀ k, (Arg k → Ω) → Finset Ω) {b : Ω} {B : Set Ω}
    {c : Cardinal.{u}} (reg : c.IsRegular) (unc : ℵ₀ < c) (ops : #Op ≤ ℵ₀)
    (loc : ∀ x < b, #(Iio x) < c) (seed : #B < c) :
    ∃ A : Set Ω, B ⊆ A ∧ #A < c ∧
      (∀ k x, (∀ i, x i ∈ A) → ∀ y ∈ F k x, y ∈ A) ∧
      (∀ x ∈ A, x < b → ∀ y < x, y ∈ A) := by
  classical
  obtain ⟨A,inside,small,closed,down⟩ := exists_small_hull (byList F) reg unc ops loc seed
  refine ⟨A,inside,small,?_,down⟩
  intro k x xs y hy
  let L := List.ofFn (x ∘ (Fintype.equivFin (Arg k)).symm)
  have len : L.length = Fintype.card (Arg k) := by simp [L]
  refine closed k L ?_ y ?_
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact xs _
  · have decode : (fun i => L.get (Fin.cast len.symm (Fintype.equivFin (Arg k) i))) = x := by
      funext i
      simp [L]
    unfold byList
    rw [dif_pos len,decode]
    exact hy

end LogicUnity.CrossRepo.ReflectionSmallHull

#print axioms LogicUnity.CrossRepo.ReflectionSmallHull.exists_typed_hull
