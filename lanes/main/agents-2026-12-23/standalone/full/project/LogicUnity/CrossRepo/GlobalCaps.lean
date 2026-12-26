-- Origin: logic-unity, module LogicUnity.CrossRepo.GlobalCaps; 28 of 41 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import LogicUnity.CrossRepo.CapCeiling

/-! # GlobalCaps

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`simultaneous_global_caps`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61

open scoped Ordinal Classical

universe u

private abbrev O := Ordinal.{0}

variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Rows}

/-- Refine a positive assignment downwards, realizing every bounded
cap while keeping positive reach at the original unbounded sources.
The input assignment can already lie below a prescribed ceiling. -/
theorem simultaneous_global_caps (hR : presents (·≤1) true R)
    {f g : ι→O} (S U : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S ∪ U,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (unb : ∀ i∈U,f i∈unboundedRowOne R)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S ∪ U,R 1 (g i) ((t i).val g)) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S ∪ U,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i∈S,RowOneExactCap R (h i) ((t i).val h)) := by
  have orig (i : ι) (hi : i∈S ∪ U) : R 1 (f i) ((t i).val f) := by
    rcases Finset.mem_union.mp hi with si|ui
    · exact ((caps i si).2 _ (caps i si).1).mpr le_rfl
    · apply unb i ui
      have iv := tv i hi
      have cmp := EpsTerm.lt_transport fm gm fe ge iv
        (show (EpsTerm.eps i).Valid f from trivial) (EpsTerm.transfer_valid fm gm fe ge _ iv)
        (show (EpsTerm.eps i).Valid g from trivial)
      exact le_of_not_gt (cmp.not.mpr (presented_row_le hR le_rfl (pos i hi)).not_gt)
  obtain ⟨h,hm,he,hp,le,_,_,minimal⟩ := positive_minimal (p:=0) (S ∪ U) t gm ge pos
  refine ⟨h,hm,he,hp,le,fun i si=>?_⟩
  exact selected_exact_of_minimal hR (S ∪ U) t fm fe tv orig hm he hp minimal i
    (Finset.mem_union_left _ si) (caps i si) (epsilon_pos (he i))

end LogicUnity.CrossRepo
