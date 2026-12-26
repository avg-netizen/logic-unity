-- Origin: logic-unity, module LogicUnity.CrossRepo.DotBuchholzReferenceOrdering; 33 of 43 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotBuchholzReferenceSparse

/-! # DotBuchholzReferenceOrdering

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotBuchholzReference:
`linearize`.
-/

namespace LogicUnity.CrossRepo.DotBuchholzReference

open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO

/-- A finite forest gets an order by restricting the actual DFS order of
its sparse history chart to the real pins. Ghost pins are never encoded
in the resulting pattern. -/
theorem linearize {n : ℕ} (R : Fin n→Fin n→Prop) (hR : IsForest R) :
    ∃ e : Fin n ≃ Fin n,
      (∀ i j, R (e i) (e j) → i≤j) ∧
      ∀ i j k, i≤j → j≤k → R (e i) (e k) → R (e i) (e j) := by
  classical
  let g : Fin n→ℕ := fun x => (slot R hR x).val
  have injective : Function.Injective g := fun x y h => slot_inj R hR (Fin.ext h)
  let S := Finset.univ.image g
  have card : S.card=n := by
    simp [S,Finset.card_image_of_injective _ injective]
  let sort := S.orderEmbOfFin card
  have ex (i : Fin n) : ∃ x : Fin n, g x=sort i := by
    obtain ⟨x,_,h⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem card i)
    exact ⟨x,h⟩
  choose f hf using ex
  have f_inj : Function.Injective f := by
    intro i j h
    exact sort.injective ((hf i).symm.trans ((congrArg g h).trans (hf j)))
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f_inj)
  have A := derived_isOrderedDoubleForest (chart R).hist (chart R).M (chart R).lvl
  have hidx (i : Fin n) : (slot R hR (e i)).val = sort i := hf i
  refine ⟨e,?_ ,?_⟩
  · intro i j r
    have rel := (slot_relation R hR _ _).2 r
    exact (sort.le_iff_le).1 (by simpa only [hidx] using A.inc₁ rel)
  · intro i j k ij jk r
    have rel := (slot_relation R hR _ _).2 r
    apply (slot_relation R hR _ _).1
    exact A.convex₁ (by simpa only [hidx] using sort.monotone ij)
      (by simpa only [hidx] using sort.monotone jk) rel

end LogicUnity.CrossRepo.DotBuchholzReference
