-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3TransfiniteInitialValues; 35 of 52 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstIndex
import LogicUnity.CrossRepo.DotWalls3TransfiniteIndexTransfer

/-! # DotWalls3TransfiniteInitialValues

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3Transfinite:
`lhB_eq_lhValN_two_below_first`.
-/

namespace LogicUnity.CrossRepo.DotWalls3Transfinite

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)

open LogicUnity.CrossRepo.R3CoreAgreement

open Alexander313.Carlson (coreBound)

open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure

open scoped Ordinal

/-- Exact agreement of the actual hard-wall enumeration below the
first third-row target with the already calibrated R2 values. -/
theorem lhB_eq_lhValN_two_below_first {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z B:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T) (tb:T < B):
    ∀ i < canonicalAnswer 2,lhB R B i=lhValN 2 i := by
  let C:=canonicalAnswer 2
  obtain ⟨CB,HC⟩:=first_target_index hR first zt edge tb
  have big:coreBound < T:=(coreBound_lt_third_source hR zt edge).trans zt
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro ic
    have ib:i < thetaB R B:=ic.trans CB
    have it:lhB R B i < T:=HC ▸ lhB_strictMono ic CB
    have ht:lhValN 2 i < T:=(lhValN_two_lt ic).trans big
    rcases lt_trichotomy (lhB R B i) (lhValN 2 i) with lt|eq|gt
    · have mem:lhB R B i∈canonicalRange 2:=
        (wall_below_first_target_iff hR first zt edge it).1 (lhB_wall ib)
      let j:=valueIndex ⟨lhB R B i,mem⟩
      have jc:j < C:=valueIndex_lt_answer ⟨lhB R B i,mem⟩
      have je:lhValN 2 j=lhB R B i:=lhValN_valueIndex ⟨lhB R B i,mem⟩
      have ji:j < i:=by
        by_contra! ij
        rcases ij.lt_or_eq with h|h
        · exact lt.not_ge (je ▸ (lhValN_strictMono h jc).le)
        · exact lt.ne (h ▸ je.symm)
      have ej:lhB R B j=lhB R B i:=(ih j ji jc).trans je
      exact False.elim ((lhB_strictMono ji ib).ne ej)
    · exact eq
    · have hw:HardWall R (lhValN 2 i):=
        (wall_below_first_target_iff hR first zt edge ht).2 (lhValN_mem ic)
      obtain ⟨j,jb,je⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=B) ⟨ht.trans tb,hw⟩
      have ji:j < i:=lhB_index_lt jb ib (je ▸ gt)
      have e:lhValN 2 j=lhValN 2 i:=(ih j ji (ji.trans ic)).symm.trans je
      exact False.elim ((lhValN_strictMono ji ic).ne e)

end LogicUnity.CrossRepo.DotWalls3Transfinite
