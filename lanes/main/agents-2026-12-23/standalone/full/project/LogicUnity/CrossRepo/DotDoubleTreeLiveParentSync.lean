-- Origin: logic-unity, module LogicUnity.CrossRepo.DotDoubleTreeLiveParentSync; 10 of 84 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO

/-! # DotDoubleTreeLiveParentSync

2 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent:
`pinAt`, `pinPerm`.
-/

namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw

open DoubleTreeQiDerivedWQO

/-- Derived charts are indexed by DFS slots; these are not raw row names. -/
def pinAt {k} (D : DerivedQiDiagram k) (i : Fin (D.M+1)) : Fin (D.M+1) :=
  ⟨(derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt),
    Nat.lt_succ_of_le (mem_derivedPins_iff.mp (List.getElem_mem _))⟩

noncomputable def pinPerm {k} (D : DerivedQiDiagram k) : Fin (D.M+1) ≃ Fin (D.M+1) :=
  Equiv.ofBijective (pinAt D) (Finite.injective_iff_bijective.mp (by
    intro i j e
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (derivedPins_nodup D.hist D.M D.lvl)).mp
      (congrArg Fin.val e)))

end LogicUnity.CrossRepo.DotDoubleTreeLiveParent
