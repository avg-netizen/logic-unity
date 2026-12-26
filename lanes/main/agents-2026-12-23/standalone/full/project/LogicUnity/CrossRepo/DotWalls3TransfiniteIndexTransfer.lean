-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3TransfiniteIndexTransfer; 8 of 99 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3TransfiniteSuccessor
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
import LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

/-! # DotWalls3TransfiniteIndexTransfer

2 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3Transfinite:
`lhB_index_lt`.
-/

namespace LogicUnity.CrossRepo.DotWalls3Transfinite

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure

open RnCarlsonRecurrence (AddIndecomp addIndecomp_add_lt)

open scoped Ordinal

variable {rows:Rows} {n:ℕ}

theorem lhB_index_le {B i j:O} (hi:i < thetaB rows B) (hj:j < thetaB rows B)
    (h:lhB rows B i≤lhB rows B j):i≤j:=by
  by_contra! no
  exact (lhB_strictMono no hi).not_ge h

theorem lhB_index_lt {B i j:O} (hi:i < thetaB rows B) (hj:j < thetaB rows B)
    (h:lhB rows B i < lhB rows B j):i < j:=by
  have le:=lhB_index_le hi hj h.le
  exact lt_of_le_of_ne le (fun eq=>h.ne (by rw [eq]))

end LogicUnity.CrossRepo.DotWalls3Transfinite
