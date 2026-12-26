-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralIndex; 28 of 122 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3TransfiniteSuccessor
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
import LogicUnity.CrossRepo.Walls3OmegaPowOmegaClosure

/-! # DotWalls3TransfiniteGeneralIndex

2 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3Transfinite:
`lhB_succ_exact`.
-/

namespace LogicUnity.CrossRepo.DotWalls3Transfinite

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)

open RnCarlsonRecurrence (AddIndecomp)

open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure

open scoped Ordinal

variable {rows:Rows} {n:ℕ}

theorem lhB_one_exact (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {B:O} (hB:0 < B) (h1:1 < thetaB rows B):
    lhB rows B 1=1 := by
  have hz:=lhB_zero hR hn hB
  have one_le:1≤lhB rows B 1:=Order.one_le_iff_pos.2
    (hz ▸ lhB_strictMono zero_lt_one h1)
  have oneB:1 < B:=one_le.trans_lt (lhB_lt_B h1)
  have oneW:Wall (rows 1) 1:=by
    have p:1∈PosMinSet rows n:=by
      simpa using add_one_mem_posMinSet hR hn (zero_mem_posMinSet hR hn)
    exact signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n p)
  obtain ⟨i,ib,eq⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨oneB,oneW⟩
  have ip:0 < i:=by
    apply pos_iff_ne_zero.2
    intro z
    rw [z,hz] at eq
    exact zero_ne_one eq
  have il: i≤1:=by
    by_contra! bad
    exact (lhB_strictMono bad ib).not_ge (eq.symm ▸ one_le)
  have ie:i=1:=le_antisymm il (Order.one_le_iff_pos.2 ip)
  rwa [ie] at eq

theorem lhB_succ_exact (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B a:O} (hB:AddIndecomp B) (as':a+1 < thetaB rows B):
    lhB rows B (a+1)=lhB rows B a+1 := by
  have aB:a < thetaB rows B:=(lt_add_one a).trans as'
  have oneB:1 < thetaB rows B:=(show 1≤a+1 from le_add_self).trans_lt as'
  rw [lhB_add hR hn hB aB oneB,lhB_one_exact hR (by omega) hB.1 oneB]

end LogicUnity.CrossRepo.DotWalls3Transfinite
