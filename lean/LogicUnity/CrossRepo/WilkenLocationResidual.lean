import LogicUnity.CrossRepo.WilkenLocationSection
import LogicUnity.CrossRepo.WilkenBridgeBelowBHOPriorElimination
import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictReduction
import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

/-!
# Exact residual test for the whole section
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgePostDiagonalRepairedWalls
open WilkenBridgePostDiagonalTransfiniteWalls
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open private omega_lt_svo omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (V Sec base_fixes V_lt_svo)
open HeightThetaSvo hiding O
open RnTernaryVeblen
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_succ_finite)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open DotWilkenBridgeTransfiniteStrictReduction (logend_of_power)
open WilkenBridgeBelowBHOPriorElimination (repaired_post_transfinite_landmark_global_wall_uncond)
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 6000000

def ExactWall (a : O) : Prop := lhVal a=(trackingPair [] a).total

theorem zero_wall : ExactWall 0 := lhVal_zero.trans empty_tracking_zero_total.symm

theorem transfinite_comparison {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<second) :
    let a := postTransfiniteLandmark δ
    kappaVal R a = fixedOps.kappa [] a ∧ muVal R a = muBase 1 a ∧
    (∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j) ∧
    (ExactWall a ↔ ExactWall (logend δ)) := by
  have B : δ<postTransfiniteLandmark δ := (proper D).trans_eq (post_eq_V _ _)
  have S : postTransfiniteLandmark δ<smallVeblenOrdinal :=
    (post_eq_V _ _).symm.trans_lt ((landmark_lt D).trans second_svo)
  obtain ⟨K,_,M,_,_,Nu,_⟩ := post_transfinite_native_repaired_bridge hR W B S
  obtain ⟨_,Q,L⟩ := transfinite_exact hR W D
  have T := (repaired_post_transfinite_landmark_global_wall_uncond W B S).1
  intro a
  refine ⟨K,Q,(fun j J=>Nu j (J.trans_eq Q)),?_⟩
  unfold ExactWall
  rw [L,T,←Nu _ le_rfl,M]
  exact add_right_inj _

theorem transfinite_agreement_iff {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<second) :
    Agreement R (postTransfiniteLandmark δ) ↔ ExactWall (logend δ) := by
  obtain ⟨K,Q,V,U⟩ := transfinite_comparison hR W D
  exact ⟨fun h=>U.1 h.2.2.2,fun h=>⟨K,Q,V,U.2 h⟩⟩

theorem successor_agreement {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<second) :
    Agreement R (postTransfiniteLandmark (δ+1)) := by
  have L := NativeMuFirstLevel.eps_limit second_eps (one_lt_of_eps second_eps).pos
  apply (transfinite_agreement_iff hR (W.trans (lt_add_one _).le) (L.add_one_lt D)).2
  rw [DotWilkenBridgeFiniteBranchWallsArithmetic.finite_logend_add_one]
  exact zero_wall

theorem power_probe {R : Rows} (hR : presents (·≤2) false R)
    {r : O} (P : 0<r) (B : r<second) :
    Agreement R (postTransfiniteLandmark ((ω:O)^r)) ↔ ExactWall r := by
  have W : (ω:O) ≤ (ω:O)^r :=
    (opow_one _).symm.trans_le ((isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P))
  have D := ((isNormal_opow one_lt_omega0).strictMono B).trans_eq second_eps
  rw [transfinite_agreement_iff hR W D,logend_of_power]

theorem all_landmarks_iff {R : Rows} (hR : presents (·≤2) false R) :
    (∀ δ,ω≤δ→δ<second→Agreement R (postTransfiniteLandmark δ)) ↔
      ∀ r<second,ExactWall r := by
  constructor
  · intro H r B
    rcases eq_zero_or_pos r with rfl|P
    · exact zero_wall
    · exact (power_probe hR P B).1 (H _
        ((opow_one _).symm.trans_le ((isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P)))
        (((isNormal_opow one_lt_omega0).strictMono B).trans_eq second_eps))
  · intro H δ W D
    exact (transfinite_agreement_iff hR W D).2 (H _ ((Wilken2021.logend_le_self δ).trans_lt D))

#print axioms zero_wall
#print axioms transfinite_comparison
#print axioms transfinite_agreement_iff
#print axioms successor_agreement
#print axioms power_probe
#print axioms all_landmarks_iff
end
end LogicUnity.CrossRepo.WilkenLocation
