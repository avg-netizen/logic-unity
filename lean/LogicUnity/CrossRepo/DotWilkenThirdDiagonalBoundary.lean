import LogicUnity.CrossRepo.WilkenLocationAgreement
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# The exact cap and wall at the first host of a finite diagonal, given the lower bound
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary
open WilkenLocation
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
open DotAnswerCoreWall (native_kappa_gt_one on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalFan DotWilkenBridgePostDiagonalRealize
open DotWilkenBridgeMixedCapExact
open RnKappaIndex (laws)
open WilkenBridgePostDiagonalTransfiniteHosts (later_grid_carry_of_mem_bar)
noncomputable section
set_option maxHeartbeats 5400000

/-- An aligned limit grid can only occur before the terminal cap.
In particular a completed diagonal threshold always admits the next power. -/
theorem threshold_admits_successor {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (n : ℕ)
    (Q : (ω:O)^(edge a (n+1))≤muVal R a) :
    (ω:O)^(edge a (n+1)+1)≤muVal R a := by
  have I : (ω:O)^(edge a (n+1))<muVal R a := Q.lt_of_ne fun Eq=>
    (terminal_limit_no_successor_grid hR AA E (edge_limit E n) Eq) ⟨_,(edge_carry E n).2.1⟩
  obtain ⟨v,_,V⟩ := muVal_exists_opow hR AA E
  have F := (isNormal_opow one_lt_omega0).strictMono
  exact (F.monotone (add_one_le_of_lt (F.lt_iff_lt.1 (I.trans_eq V)))).trans_eq V.symm

theorem exact_at_first_threshold {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (n : ℕ)
    (Q : (ω:O)^(edge a (n+1))≤muVal R a)
    (Small : ∀ b<a,IsEps b→muVal R b<(ω:O)^edge b (n+1)) :
    muVal R a=(ω:O)^(edge a (n+1)+1) ∧ lhVal a=peak R a n :=
  first_peak hR AH E n
    (threshold_admits_successor hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E n Q) Small

theorem second_segment_excludes_higher_edges {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a≤second) (E : IsEps a) {n : ℕ} (N : 1<n) :
    muVal R a < (ω:O)^edge a (n+1) := by
  rcases B.eq_or_lt with rfl|L
  · rw [(second_native hR).1,second_cap]
    apply (isNormal_opow one_lt_omega0).strictMono
    have U : edge second (1+1)+1<edge second (1+1+1) := by
      calc
        _ < edge second (1+1)+second := (add_lt_add_iff_left _).2 (one_lt_of_eps E)
        _ = _ := (edge_succ second (1+1)).symm
    exact U.trans_le ((edge_strict E).monotone (Nat.succ_le_succ N))
  · have T := below_self hR L E
    rw [mode_self E,←second_power E] at T
    exact T.trans_le ((isNormal_opow one_lt_omega0).monotone
      ((edge_strict E).monotone (Nat.succ_le_succ N.le)))

def nativeThreshold (R : Rows) (n : ℕ) : Set O :=
  {a | a≤nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^edge a (n+1)≤muVal R a}

theorem vertex_admits {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    vertex (n+1) ∈ nativeThreshold R n := by
  let a := vertex (n+1)
  have E := vertex_eps (n+1)
  have B := vertex_lt (n+1)
  have Q := (vertex_cap n).symm.trans_le (muBase_le_muVal_of_lt_BHO hR
    (B.trans_eq HeightChainUpper.host) E)
  exact ⟨B.le,E,((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).le.trans Q⟩

theorem least_threshold_window {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) (N : 1<n) :
    ∃ a,IsLeast (nativeThreshold R n) a ∧ second<a ∧ a≤vertex (n+1) ∧
    muVal R a=(ω:O)^(edge a (n+1)+1) ∧ lhVal a=peak R a n := by
  have V := vertex_admits hR n
  let a := sInf (nativeThreshold R n)
  have F : IsLeast (nativeThreshold R n) a := isLeast_csInf ⟨_,V⟩
  obtain ⟨AH,E,Q⟩ := F.1
  have Small (b : O) (B : b<a) (BE : IsEps b) :
      muVal R b<(ω:O)^edge b (n+1) :=
    lt_of_not_ge fun P=>B.not_ge (F.2 ⟨B.le.trans AH,BE,P⟩)
  refine ⟨a,F,lt_of_not_ge fun B=>(second_segment_excludes_higher_edges hR B E N).not_ge Q,
    F.2 V,exact_at_first_threshold hR AH E n Q Small⟩

#print axioms threshold_admits_successor
#print axioms exact_at_first_threshold
#print axioms second_segment_excludes_higher_edges
#print axioms vertex_admits
#print axioms least_threshold_window
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalBoundary
