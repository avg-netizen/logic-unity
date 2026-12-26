-- Origin: logic-unity, module LogicUnity.CrossRepo.RnNuCopies; 30 of 249 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Alexander313.Wilken.PureRelationsFiniteReflection
import LogicUnity.CrossRepo.RnLimitIterationCode
import LogicUnity.CrossRepo.RnSerialCalibrationShift
import LogicUnity.CrossRepo.RnWilken313

/-! # RnNuCopies

2 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnNu:
`Match`, `preserve`.
-/

namespace LogicUnity.CrossRepo.RnNu

open Ordinal OriginalProblems.Patterns

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnLimitIterationCode (iterationSup value_lt_iterationSup)

open scoped Ordinal

variable {rows : Rows}

local notation "S" => iterationSup

local notation "C" => iterationSup * ω

local notation "T" => iterationSup * ω + iterationSup

local notation "B" => RnLimitRowCode.value

open Alexander313.Wilken.PureRelations (R1 R2 PreservesPattern)

/-- Two increasing pairs have the same atomic diagram. -/
def Match (rows : Rows) (a b x y : Ord) : Prop :=
  x < y ∧ (rows 1 x y ↔ rows 1 a b) ∧ (rows 2 x y ↔ rows 2 a b)

theorem preserve (hR : presents (· ≤ 2) false rows) {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ a ∈ F, ∀ b ∈ F, a < b → Match rows a b (f a) (f b)) : PreservesPattern F f := by
  have mono : ∀ a ∈ F, ∀ b ∈ F, f a < f b ↔ a < b := by
    intro a ha b hb
    refine ⟨fun l => ?_,fun l => (h a ha b hb l).1⟩
    rcases lt_trichotomy a b with t | rfl | t
    · exact t
    · exact absurd l (lt_irrefl _)
    · exact absurd l (h b hb a ha t).1.not_gt
  have eq : ∀ a ∈ F, ∀ b ∈ F, f a = f b ↔ a = b := by
    intro a ha b hb
    rw [le_antisymm_iff, le_antisymm_iff (a := a)]
    simp only [← not_lt,mono a ha b hb,mono b hb a ha]
  have row : ∀ a ∈ F, ∀ b ∈ F, (rows 1 (f a) (f b) ↔ rows 1 a b) ∧
      (rows 2 (f a) (f b) ↔ rows 2 a b) := by
    intro a ha b hb
    rcases lt_trichotomy a b with t | rfl | t
    · exact (h a ha b hb t).2
    · exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have l := (mono b hb a ha).2 t
      exact ⟨iff_of_false (fun r => l.not_ge (rows_le hR (by decide) r))
          (fun r => t.not_ge (rows_le hR (by decide) r)),
        iff_of_false (fun r => l.not_ge (rows_le hR le_rfl r))
          (fun r => t.not_ge (rows_le hR le_rfl r))⟩
  rw [(RnWilken313.agree hR).1,(RnWilken313.agree hR).2] at row
  exact ⟨eq,mono,fun a ha b hb => (row a ha b hb).1,fun a ha b hb => (row a ha b hb).2⟩

end LogicUnity.CrossRepo.RnNu
