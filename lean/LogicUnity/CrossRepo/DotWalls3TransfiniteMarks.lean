import LogicUnity.CrossRepo.DotWalls3TransfiniteBound
import LogicUnity.CrossRepo.Walls3LaneMin1Source

/-! Arithmetic data for all the new wall stages, including the
first target and the full R2-index limit, for use in the row
comparison reduction. -/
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

noncomputable def towerOffset (T a:O):O:=
  if a=canonicalAnswer 2 then T+T else towerR T a

noncomputable def towerWall (T a:O):O:=
  if a=0 then T else towerM T a+towerOffset T a

theorem towerWall_zero (T:O):towerWall T 0=T:=by simp [towerWall]
theorem towerWall_eq {T a:O} (ha:0 < a):
    towerWall T a=towerM T a+towerOffset T a:=by simp [towerWall,ha.ne']
theorem towerOffset_le {T a:O} (big:coreBound < T) (le:a≤canonicalAnswer 2):
    towerOffset T a≤T+T:=by
  rcases le.lt_or_eq with h|h
  · rw [towerOffset,if_neg h.ne]
    exact (add_le_add_iff_left T).2 ((lhValN_two_lt h).trans big).le
  · rw [h,towerOffset,if_pos rfl]

theorem towerWallStage {R:Rows} (hR:presents (· ≤ 3) false R)
    {T x a:O} (first:RowTargetsAbove R 3 T) (xt:x < T) (edge:R 3 x T)
    (ap:0 < a) (ac:a≤canonicalAnswer 2) :
    WallStage R 3 (towerM T a) (towerOffset T a) := by
  rcases ac.lt_or_eq with h|h
  · have big:coreBound < T:=(coreBound_lt_third_source hR xt edge).trans xt
    have pos:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR xt edge first
    have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide) (posMinSet_subset_signedMinSet R 3 pos)
    rw [towerOffset,if_neg h.ne]
    exact R3_wallStage_transfinite hR (zero_le.trans_lt big) big hw
      (first_third_root_eq_coreBound hR first xt edge).2 pos a ap h
  · rw [h,towerOffset,if_pos rfl]
    exact R3_first_target_stage_at_R2Answer hR first xt edge

theorem towerWall_positive {R:Rows} (hR:presents (· ≤ 3) false R)
    {T x a:O} (first:RowTargetsAbove R 3 T) (xt:x < T) (edge:R 3 x T)
    (ac:a≤canonicalAnswer 2):towerWall T a∈PosMinSet R 3 := by
  rcases eq_zero_or_pos a with rfl|ap
  · rw [towerWall_zero];exact first_row3_target_mem_posMinSet hR xt edge first
  · rw [towerWall_eq ap];exact (towerWallStage hR first xt edge ap ac).positive

theorem towerWall_hard {R:Rows} (hR:presents (· ≤ 3) false R)
    {T x a:O} (first:RowTargetsAbove R 3 T) (xt:x < T) (edge:R 3 x T)
    (ac:a≤canonicalAnswer 2):HardWall R (towerWall T a) :=
  signedMinSet_subset_hardWall hR (by decide)
    (posMinSet_subset_signedMinSet R 3 (towerWall_positive hR first xt edge ac))

theorem towerM_le_wall (T a:O):towerM T a≤towerWall T a:=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp [towerM,towerWall]
  · rw [towerWall_eq ap];exact le_self_add

theorem towerWall_mul_omega {T a:O} (hp:0 < T) (big:coreBound < T) (al:a < canonicalAnswer 2):
    towerWall T a*ω=towerM T (a+1):=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp [towerM,towerWall]
  · rw [towerWall_eq ap,towerOffset,if_neg al.ne,towerM_succ hp big ap al]

/-- All certified hard-cut marks used in the comparison. -/
def TowerHardMark (T b:O):Prop:=∃ a≤canonicalAnswer 2,∃ k:ℕ,b=towerWall T a*(k:O)

theorem TowerHardMark.hard {R:Rows} (hR:presents (· ≤ 3) false R)
    {T x b:O} (first:RowTargetsAbove R 3 T) (xt:x < T) (edge:R 3 x T)
    (mark:TowerHardMark T b):HardWall R b:=by
  obtain ⟨a,ac,k,rfl⟩:=mark
  exact hardWall_mul_nat hR (by decide) (towerWall_hard hR first xt edge ac) k

#print axioms towerWallStage
#print axioms TowerHardMark.hard
end LogicUnity.CrossRepo.DotWalls3Transfinite
