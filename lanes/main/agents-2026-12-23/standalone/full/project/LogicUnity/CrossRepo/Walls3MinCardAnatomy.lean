-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3MinCardAnatomy; 21 of 1001 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3Min1ShiftBarrier
import LogicUnity.CrossRepo.Walls3PureBlockReduction

/-! # Walls3MinCardAnatomy

2 of the 35 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3MinCardAnatomy:
`tblN_eq_iff_of_strictMono`.
-/

namespace LogicUnity.CrossRepo.Walls3MinCardAnatomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.Walls3PureBlockReduction

open LogicUnity.CrossRepo.Walls3Min1ShiftBarrier

open scoped Ordinal

abbrev O := Ordinal.{0}

section Helpers

variable {rows : Rows} {level : ℕ}

/-- Characterization of `tblN` agreement for two strictly increasing tuples. -/
theorem tblN_eq_iff_of_strictMono {m : ℕ} {w u : Fin (m + 1) → O}
    (hw : StrictMono w) (hu : StrictMono u) :
    tblN rows level (m + 1) (ext0 u) = tblN rows level (m + 1) (ext0 w) ↔
      ∀ (i j : Fin (m + 1)) (r : Fin level),
        rows (r.val + 1) (u i) (u j) ↔ rows (r.val + 1) (w i) (w j) := by
  constructor
  · intro heq i j r
    have h := congrFun (congrArg Prod.snd (congrFun (congrFun heq i) j)) r
    simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte,
      decide_eq_decide] at h
    exact h
  · intro hiff
    funext i j
    refine Prod.ext ?_ ?_
    · simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hu.le_iff_le.trans hw.le_iff_le.symm)
    · funext r
      simp only [tblN, ext0, RnFiniteDiagramCap.assign, i.isLt, j.isLt, ↓reduceDIte]
      exact decide_eq_decide.2 (hiff i j r)

end Helpers

end LogicUnity.CrossRepo.Walls3MinCardAnatomy
