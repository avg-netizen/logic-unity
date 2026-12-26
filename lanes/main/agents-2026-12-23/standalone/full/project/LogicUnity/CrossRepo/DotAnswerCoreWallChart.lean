-- Origin: logic-unity, module LogicUnity.CrossRepo.DotAnswerCoreWallChart; 12 of 144 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative
import LogicUnity.CrossRepo.RnCarlsonRecurrence

/-! # DotAnswerCoreWallChart

2 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotAnswerCoreWall:
`admissible_epsilon`, `A`.
-/

namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open RnKappaIndex (Min1 Laws)

open RnKappaRecursion

open Proofs.N61 (canonicalAnswer)

open RnCarlsonRecurrence (AddIndecomp smallInterval_recurrence addIndecomp_opow_omega)

open RnSerialCalibration (rows2_rows1 rows_refl)

theorem admissible_epsilon {α : O} (hε : (ω : O)^α=α) :
    1 < α ∧ AddIndecomp α := by
  refine ⟨?_,hε ▸ addIndecomp_opow_omega α⟩
  by_contra h
  have h₁ : α ≤ 1 := le_of_not_gt h
  rcases eq_zero_or_pos α with rfl|p
  · simp at hε
  · have e : α=1 := h₁.antisymm (Order.one_le_iff_pos.mpr p)
    subst α
    rw [Ordinal.opow_one] at hε
    exact Ordinal.one_lt_omega0.ne hε.symm

noncomputable abbrev A : O := canonicalAnswer 2

end LogicUnity.CrossRepo.DotAnswerCoreWall
