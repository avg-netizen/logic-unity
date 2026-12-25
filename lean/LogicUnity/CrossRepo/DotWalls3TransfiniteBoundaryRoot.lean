import LogicUnity.CrossRepo.DotWalls3TransfiniteNoChain

/-! The actual wall enumeration is cofinal in precisely T·E
at index E, not merely bounded below by this ordinal. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem boostLimit_isSuccLimit:Order.IsSuccLimit boostLimit := by
  rw [←boostLimit_epsilon]
  exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0
    ((zero_lt_canonicalAnswerN (by decide:1≤2)).trans boostLimit_gt_C).ne'

theorem boost_index_lt_limit (k:ℕ):boostIndex k < boostLimit :=
  (boostIndex_lt_succ k).trans_le (Ordinal.le_iSup boostIndex (k+1))

theorem boostWall_lt_frontier {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ie:i < boostLimit):
    indexedWall R (coreBoundN 3) T i < T*boostLimit := by
  have tp:0 < T:=zero_le.trans_lt zt
  have wp:0 < indexedWall R (coreBoundN 3) T i:=
    (mul_pos tp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_indexedWall R _ _ _)
  have room:indexedR R (coreBoundN 3) T i≤towerM T i:=by
    rcases eq_zero_or_pos i with rfl|ip
    · have hz:lhB R (coreBoundN 3) 0=0:=lhB_zero hR (by decide:1≤3)
        (coreBoundN_isSuccLimit (by decide:1≤3)).bot_lt
      simp [indexedR,towerM,hz]
    · exact boost_room hR first zt edge ip ie
  calc
    indexedWall R (coreBoundN 3) T i < indexedWall R (coreBoundN 3) T i*ω:=by
      simpa using (Ordinal.isNormal_mul_right wp).strictMono Ordinal.one_lt_omega0
    _ = towerM T (i+1):=indexedWall_mul_omega room
    _ < towerM T boostLimit:=(towerM_mono tp) (boostLimit_isSuccLimit.succ_lt ie)
    _ = T*boostLimit:=by unfold towerM; rw [boostLimit_epsilon]

theorem lhB_below_boost_frontier {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ie:i < boostLimit):
    lhB R (coreBoundN 3) i < T*boostLimit := by
  obtain ⟨k,ik⟩:=Ordinal.lt_iSup_iff.1 ie
  have S:=boost_all hR first zt edge k
  have ij:i < towerM (canonicalAnswer 2) (boostIndex k):=ik.trans (boostIndex_lt_succ k)
  exact (lhB_strictMono ij S.idx).trans
    (S.index_eq ▸ boostWall_lt_frontier hR first zt edge (boost_index_lt_limit k))

theorem boost_frontier_is_wall_sup {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    (⨆ i:Set.Iio boostLimit,lhB R (coreBoundN 3) i.1)=T*boostLimit := by
  haveI:Small.{0} (Set.Iio boostLimit):=small_Iio _
  have tp:0 < T:=zero_le.trans_lt zt
  apply le_antisymm
  · exact Ordinal.iSup_le fun i=>(lhB_below_boost_frontier hR first zt edge i.2).le
  · have eq:T*boostLimit=towerM T boostLimit:=by unfold towerM;rw [boostLimit_epsilon]
    rw [eq,←boostM_sup tp]
    apply Ordinal.iSup_le
    intro k
    have S:=boost_all hR first zt edge k
    calc towerM T (boostIndex k) ≤ indexedWall R (coreBoundN 3) T (boostIndex k):=
          towerM_le_indexedWall R _ _ _
      _ = lhB R (coreBoundN 3) (boostIndex (k+1)):=S.index_eq.symm
      _ ≤ _ := Ordinal.le_iSup (fun i:Set.Iio boostLimit=>lhB R (coreBoundN 3) i.1)
        ⟨boostIndex (k+1),boost_index_lt_limit (k+1)⟩

theorem boost_frontier_min1 {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    Min1 (R 1) (T*boostLimit) := by
  intro u hu r
  rw [←boost_frontier_is_wall_sup hR first zt edge] at hu
  obtain ⟨i,ui⟩:=Ordinal.lt_iSup_iff.1 hu
  have hw:=lhB_wall (boost_input_positive hR first zt edge i.2).1
  exact hw u ui.le _ (lhB_below_boost_frontier hR first zt edge i.2) r

theorem boost_frontier_kappa {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (idx:boostLimit<thetaB R (coreBoundN 3)):
    kappaB R (coreBoundN 3) boostLimit=T*boostLimit :=
  (iSup_lhB_eq_kappaB_limit hR (by decide) boostLimit_isSuccLimit idx).symm.trans
    (boost_frontier_is_wall_sup hR first zt edge)

#print axioms boost_frontier_is_wall_sup
#print axioms boost_frontier_min1
#print axioms boost_frontier_kappa
end LogicUnity.CrossRepo.DotWalls3Transfinite
