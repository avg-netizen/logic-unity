-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3TransfiniteR2Index; 3 of 159 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3TransfiniteSuccessor
import LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

/-! # DotWalls3TransfiniteR2Index

1 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3Transfinite:
`lhValN_two_lt`.
-/

namespace LogicUnity.CrossRepo.DotWalls3Transfinite

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.R3FirstBound (S2 S2_presents)

open LogicUnity.CrossRepo.R3CoreAgreement

open Alexander313.Carlson (coreBound)

open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure

open scoped Ordinal

theorem lhValN_two_lt {a:O} (ha:a < canonicalAnswer 2):lhValN 2 a < coreBound:=by
  rw [←coreBoundN_two_eq_coreBound]
  exact lhValN_lt_coreBoundN ha

end LogicUnity.CrossRepo.DotWalls3Transfinite
