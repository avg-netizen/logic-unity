import LogicUnity.CrossRepo.DotWalls3TransfiniteR2Index

/-! At the limit of all order-two wall indices the new reach is
supplied by the actual first third-row target. This gives a positive
hard wall at the boundary itself, not just a cofinal lower bound. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem towerR_full_limit (H:O):
    (⨆ i:Set.Iio (canonicalAnswer 2),towerR H i.1)=H+coreBound := by
  haveI:Small.{0} (Set.Iio (canonicalAnswer 2)):=small_Iio _
  haveI:Nonempty (Set.Iio (canonicalAnswer 2)):=⟨⟨0,zero_lt_canonicalAnswerN (by decide)⟩⟩
  unfold towerR
  rw [←(Ordinal.isNormal_add_right H).map_iSup Ordinal.bddAbove_of_small,
      iSup_lhValN_eq_coreBoundN,coreBoundN_two_eq_coreBound]

theorem R3_wallStage_at_R2Answer {R:Rows} (hR:presents (· ≤ 3) false R)
    {H T a:O} (hp:0 < H) (big:coreBound < H) (hw:HardWall R H)
    (habs:root (R 1) H+H=H) (hP:H∈PosMinSet R 3)
    (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T):
    WallStage R 3 (towerM H (canonicalAnswer 2)) (H+T) := by
  let C:=canonicalAnswer 2
  have lim:Order.IsSuccLimit C:=canonicalAnswer_isSuccLimit (by decide)
  have cbT:coreBound < T:=(coreBound_lt_third_source hR at' edge).trans at'
  have rootT:= (first_third_root_eq_coreBound hR first at' edge).1
  have reach:R 1 coreBound T:=rootT ▸ root_mem (rowOneLaws_N hR (by decide)) T
  have bridge:R 1 (H+coreBound) (H+T):=(shift_iff_N hR (by decide) hw _ _ cbT.le 1 le_rfl (by decide)).2 reach
  have posT:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR at' edge first
  exact wallStage_limit hR (by decide) lim (towerM H) (towerR H)
    (fun i j hij _=>towerM_mono hp hij)
    (fun i j hij hj=>towerR_mono hij hj)
    (towerM_limit hp lim) (towerR_full_limit H)
    (fun i ip il=>R3_wallStage_transfinite hR hp big hw habs hP i ip il)
    (fun i ip il=>(towerW_lt_next hp big ip il).trans
      (towerM_mono hp (by simpa [Order.succ_eq_add_one] using lim.succ_lt il)))
    (hp.trans_le le_self_add) ((add_le_add_iff_left H).2 cbT.le) bridge
    (posMinSet_add_of_mem hR (by decide) hP posT)

theorem R3_first_target_stage_at_R2Answer {R:Rows} (hR:presents (· ≤ 3) false R)
    {T a:O} (first:RowTargetsAbove R 3 T) (at':a < T) (edge:R 3 a T):
    WallStage R 3 (towerM T (canonicalAnswer 2)) (T+T) := by
  have big:coreBound < T:=(coreBound_lt_third_source hR at' edge).trans at'
  have posT:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR at' edge first
  have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide)
      (posMinSet_subset_signedMinSet R 3 posT)
  exact R3_wallStage_at_R2Answer hR (zero_le.trans_lt big) big hw
    (first_third_root_eq_coreBound hR first at' edge).2 posT first at' edge

#print axioms R3_wallStage_at_R2Answer
#print axioms R3_first_target_stage_at_R2Answer
end LogicUnity.CrossRepo.DotWalls3Transfinite
