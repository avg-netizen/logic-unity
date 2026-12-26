-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3GlobalBoundBarrier; 31 of 939 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnSignedWallLemma

/-! # Walls3GlobalBoundBarrier

2 of the 47 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3GlobalBoundBarrier:
`wallSup_eq_coreBoundN_iff`, `wallSup_eq_coreBoundN_iff_rowOne_all`.
-/

namespace LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall)

open scoped Ordinal

section GlobalBoundCharacterization

variable {rows : Rows} {level : ℕ}

/-- `wallSup rows = coreBoundN level` iff every hard wall lies strictly below `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔ ∀ H, HardWall rows H → H < coreBoundN level := by
  constructor
  · intro hEq H hH
    rw [← hEq]
    exact lt_wallSup_of_hardWall hR hl hH
  · intro hall
    apply le_antisymm
    · have h0W : HardWall rows 0 :=
        signedMinSet_subset_hardWall hR hl (zero_mem_signedMinSet rows level)
      exact csSup_le ⟨0, h0W⟩ fun H hH => (hall H hH).le
    · exact coreBoundN_le_wallSup hR hl

/-- `wallSup rows = coreBoundN level` iff row 1 reflects every ordinal `≥ coreBoundN level`
down to `coreBoundN level`. -/
theorem wallSup_eq_coreBoundN_iff_rowOne_all
    (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    wallSup rows = coreBoundN level ↔
      ∀ y, coreBoundN level ≤ y → rows 1 (coreBoundN level) y := by
  constructor
  · intro hEq y hy
    rw [← hEq] at hy ⊢
    exact wallSup_rowOne_all hR hl hy
  · intro hrow
    rw [wallSup_eq_coreBoundN_iff hR hl]
    intro H hH
    by_contra hge
    push Not at hge
    exact hH (coreBoundN level) hge (H + 1) (lt_add_one H)
      (hrow (H + 1) (hge.trans (lt_add_one H).le))

end GlobalBoundCharacterization

end LogicUnity.CrossRepo.Walls3GlobalBoundBarrier
