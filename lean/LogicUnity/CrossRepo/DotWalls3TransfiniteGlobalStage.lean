import LogicUnity.CrossRepo.DotWalls3TransfiniteBootstrapLimit

/-! Uniform stages and actual indices for every exponent below the
self-extension limit, not just the selected cofinal exponents. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

theorem boost_input_positive {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ie:i < boostLimit):
    i < thetaB R (coreBoundN 3) ∧ lhB R (coreBoundN 3) i∈PosMinSet R 3 := by
  obtain ⟨k,ik⟩:=Ordinal.lt_iSup_iff.1 ie
  have S:=boost_all hR first zt edge k
  have ij:i < towerM (canonicalAnswer 2) (boostIndex k):=ik.trans (boostIndex_lt_succ k)
  have iB:=ij.trans S.idx
  refine ⟨iB,S.complete _ ?_ (lhB_wall iB)⟩
  rw [←S.index_eq]
  exact (lhB_strictMono ij S.idx).le

theorem boost_room {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ip:0 < i) (ie:i < boostLimit):
    indexedR R (coreBoundN 3) T i≤towerM T i := by
  obtain ⟨k,ik⟩:=Ordinal.lt_iSup_iff.1 ie
  exact (boost_all hR first zt edge k).room _ ip ik.le

theorem boost_stage {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ip:0 < i) (ie:i < boostLimit):
    WallStage R 3 (towerM T i) (indexedR R (coreBoundN 3) T i) := by
  have tp:0 < T:=zero_le.trans_lt zt
  have p:=first_row3_target_mem_posMinSet hR zt edge first
  have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide)
    (posMinSet_subset_signedMinSet R 3 p)
  have S:=wallStage_indexed_general hR (by decide:2≤3)
    (coreBoundN_add_indecomp (by decide:1≤3)) (boost_input_positive hR first zt edge ie).1
    tp hw (first_third_root_eq_coreBound hR first zt edge).2 p
    (fun a ai=>(boost_input_positive hR first zt edge (ai.trans_lt ie)).2)
    (fun a ap ai=>boost_room hR first zt edge ap (ai.trans_lt ie))
  exact S i ip le_rfl

theorem boost_wall_lt_core {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ie:i < boostLimit):indexedWall R (coreBoundN 3) T i < coreBoundN 3:=by
  have p:indexedWall R (coreBoundN 3) T i∈PosMinSet R 3:=by
    rcases eq_zero_or_pos i with rfl|ip
    · simpa [indexedWall] using first_row3_target_mem_posMinSet hR zt edge first
    · rw [indexedWall_eq ip]
      exact (boost_stage hR first zt edge ip ie).positive
  rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR] at p
  obtain ⟨c,hc,eq⟩:=p
  rw [←eq]
  exact canonicalValue_lt_coreBoundN hc

theorem boost_wall_actual_index {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z i:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (ie:i < boostLimit):
    towerM (canonicalAnswer 2) i < thetaB R (coreBoundN 3) ∧
    lhB R (coreBoundN 3) (towerM (canonicalAnswer 2) i)=indexedWall R (coreBoundN 3) T i := by
  let C:=canonicalAnswer 2
  let B:=coreBoundN 3
  have tb:T < B:=by simpa [indexedWall] using
    boost_wall_lt_core hR first zt edge (i:=0) ((zero_lt_canonicalAnswerN (by decide:1≤2)).trans boostLimit_gt_C)
  obtain ⟨CB,HC⟩:=first_target_index hR first zt edge tb
  exact indexed_tower_actual_index hR (by decide) (coreBoundN_add_indecomp (by decide:1≤3))
    (zero_le.trans_lt zt) (zero_lt_canonicalAnswerN (by decide)) CB HC
    (fun a ap ai=>boost_stage hR first zt edge ap (ai.trans_lt ie))
    (fun a ap ai=>boost_room hR first zt edge ap (ai.trans_lt ie))
    (fun a ai=>boost_wall_lt_core hR first zt edge (ai.trans_lt ie))
    i le_rfl

theorem exponent_lt_boost_index {a:O} (ae:a < boostLimit):
    a < towerM (canonicalAnswer 2) a := by
  let C:=canonicalAnswer 2
  have cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  rcases lt_trichotomy a C with lt|eq|gt
  · exact lt.trans_le (by
      have h: towerM C 0≤towerM C a:=(towerM_mono cp).monotone zero_le
      simpa [towerM] using h)
  · rw [eq]
    simpa [towerM] using towerM_mono cp cp
  · have pow:a<ω^a:=lt_of_le_of_ne (Ordinal.right_le_opow _ Ordinal.one_lt_omega0) (fun eq=>
      ae.not_ge (boostLimit_le_every_larger_epsilon gt eq.symm))
    have h:ω^a≤towerM C a:=by
      unfold towerM
      simpa using (mul_le_mul_left (Order.one_le_iff_pos.2 cp) (ω^a))
    exact pow.trans_le h

#print axioms boost_stage
#print axioms boost_wall_actual_index
#print axioms exponent_lt_boost_index
end LogicUnity.CrossRepo.DotWalls3Transfinite
