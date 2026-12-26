-- Origin: logic-unity, module LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag; 12 of 115 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallChart

/-! # DotAnswerCoreWallLimitTag

3 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotAnswerCoreWall:
`on_grid`, `grid_mono`, `native_kappa_gt_one`.
-/

namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open RnKappaRecursion

open RnSerialCalibration (rows_le rows2_rows1)

theorem on_grid {κ a b : O} (k : 0<κ) (da : κ∣a) (db : κ∣b) (le : a≤b) :
    ∃ q : O, b=a+κ*q := by
  obtain ⟨x,rfl⟩ := da
  obtain ⟨y,rfl⟩ := db
  have hxy : x≤y := (mul_le_mul_iff_right₀ k).mp le
  exact ⟨y-x,by rw [←mul_add,Ordinal.add_sub_cancel_of_le hxy]⟩

theorem grid_mono {κ : O} (p : 0<κ) (ν : O) : StrictMono (fun q : O=>ν+κ*q) :=
  (Ordinal.isNormal_add_right ν).strictMono.comp (Ordinal.isNormal_mul_right p).strictMono

theorem native_kappa_gt_one {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (ha : α<A) (he : (ω:O)^α=α) : 1<kappaVal rows α := by
  rw [←kappaVal_one hR]
  exact kappaVal_strictMono hR (admissible_epsilon he).1 ha

end LogicUnity.CrossRepo.DotAnswerCoreWall
