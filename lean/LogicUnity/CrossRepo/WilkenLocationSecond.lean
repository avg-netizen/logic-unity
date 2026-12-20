import LogicUnity.CrossRepo.WilkenLocationSection

/-!
# The first native host of the next diagonal power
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
noncomputable section
set_option maxHeartbeats 6000000

theorem mode_self {a : O} (E : IsEps a) : mode a a=a^(ω+1+1) := by
  rw [mode,modeExp,if_neg (omega_lt_epsilon E).le.not_gt,diagonalExp,cutExp,
    ← mul_add_one,← mul_add_one,opow_mul,show (ω:O)^a=a from E]

theorem second_mu : muBase 1 second=second^(ω+1+1)*ω := by
  have H := ternary_veblen_wilken_mu_succ_finite (δ:=ω+1+1) (η:=0)
    ((lt_add_one (ω+1)).pos) (fun L=>(lt_irrefl _ (L.add_one_lt (lt_add_one (ω+1)))))
    omega0_pos (second_svo.trans svo_lt_oneInf) (eps_after_two second_eps)
    (one_lt_of_eps second_eps).pos
  simpa only [second,zero_add,opow_one] using H

theorem second_lower {R : Rows} (hR : presents (·≤2) false R) :
    second^(ω+1+1)*ω ≤ muVal R second :=
  second_mu.symm.trans_le (muBase_le_muVal_of_lt_BHO hR
    (second_bound.trans_eq HeightChainUpper.host) second_eps)

theorem second_strict {R : Rows} (hR : presents (·≤2) false R) :
    second^(ω+1+1) < muVal R second := by
  have P : 0<second^(ω+1+1) := opow_pos _ (one_lt_of_eps second_eps).pos
  exact ((mul_one _).symm.trans_lt (mul_lt_mul_of_pos_left one_lt_omega0 P)).trans_le
    (second_lower hR)

theorem second_diagonal {R : Rows} (hR : presents (·≤2) false R) : Diagonal R second :=
  ⟨second_bound.le,second_eps,(((isNormal_opow (one_lt_of_eps second_eps)).strictMono
    (lt_add_one (ω+1))).trans (second_strict hR)).le⟩

theorem below_self {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (E : IsEps a) : muVal R a<mode a a := by
  have H := strict_before hR (tested hR (B.trans
    (second_bound.trans (nativeChainIndex_lt_A 1))).le) ((landmark_lt B).trans second_bound)
    (fun _ b _=>proper (b.trans_lt (landmark_lt B))) _ (proper B) E
  rwa [min_self] at H

theorem second_location {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a : O | a≤nativeChainIndex 1 ∧ IsEps a ∧ a^(ω+1+1)≤muVal R a} second := by
  refine ⟨⟨second_bound.le,second_eps,(second_strict hR).le⟩,?_⟩
  rintro a ⟨_,E,Q⟩
  exact le_of_not_gt fun L=>((below_self hR L E).trans_eq (mode_self E)).not_ge Q

#print axioms mode_self
#print axioms second_mu
#print axioms second_lower
#print axioms second_strict
#print axioms second_diagonal
#print axioms below_self
#print axioms second_location
end
end LogicUnity.CrossRepo.WilkenLocation
