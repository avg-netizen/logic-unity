import LogicUnity.CrossRepo.WilkenLocationValue

/-!
# Agreement at the second diagonal and a location criterion at every finite successor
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
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open WilkenBridgeBelowBHOPriorElimination
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
open WilkenBridgeFiniteArityVeblenMu hiding Ω
open FiniteArityVeblen (sec_props)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
noncomputable section
set_option maxHeartbeats 6000000

theorem vertex_agreement_of_native {R : Rows} (n : ℕ)
    (G : GridAgreement R (vertex (n+1)))
    (L : lhVal (vertex (n+1))=peak R (vertex (n+1)) n) :
    Agreement R (vertex (n+1)) := by
  rw [wall_iff_grid G,ExactWall,L,peak,vertex_wall,←G.2.1,←G.2.2 _ le_rfl,
    G.2.1,vertex_cap]

theorem vertex_first {R : Rows} (hR : presents (·≤2) false R) (n : ℕ)
    (Small : ∀ b<vertex (n+1),IsEps b→muVal R b<(ω:O)^edge b (n+1)) :
    let a := vertex (n+1)
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+((n+1:ℕ):O))≤muVal R b} a ∧
      muVal R a=(ω:O)^(edge a (n+1)+1) ∧ lhVal a=peak R a n ∧ Agreement R a := by
  intro a
  have E := vertex_eps (n+1)
  have B := vertex_lt (n+1)
  have Q := (vertex_cap n).symm.trans_le (muBase_le_muVal_of_lt_BHO hR
    (B.trans_eq HeightChainUpper.host) E)
  obtain ⟨M,L⟩ := first_peak hR B.le E n Q Small
  have G := grid_of_cap hR B E (M.trans (vertex_cap n).symm)
  refine ⟨⟨⟨B.le,E,?_⟩,?_⟩,M,L,vertex_agreement_of_native n G L⟩
  · rw [←edge_pow E]
    exact ((isNormal_opow one_lt_omega0).monotone (lt_add_one _).le).trans Q
  · rintro b ⟨_,F,U⟩
    rw [←edge_pow F] at U
    exact le_of_not_gt fun T=>(Small _ T F).not_ge U

theorem second_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R second := by
  rw [←vertex_second]
  apply vertex_agreement_of_native 1
  · rw [vertex_second]
    exact second_grid hR
  · rw [vertex_second]
    exact (second_native hR).2

theorem second_complete {R : Rows} (hR : presents (·≤2) false R) :
    let a := second
    IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ b^(ω+1+1)≤muVal R b} a ∧
      muVal R a=a^(ω+1+1)*ω ∧
      lhVal a=nuVal R a (muVal R a)+a*(a*ω+a+a+1) ∧ Agreement R a :=
  ⟨second_location hR,(second_explicit hR).1,(second_explicit hR).2,second_agreement hR⟩

theorem through_second_iff_nonweak {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a≤second,ExactWall a) ↔ ∀ a<second,¬WeakCycle R a→ExactWall a := by
  rw [←all_walls_iff_nonweak hR le_rfl]
  refine ⟨fun H a B=>H a B.le,?_⟩
  intro H a B
  rcases B.eq_or_lt with rfl|L
  · exact (second_agreement hR).2.2.2
  exact H _ L

#print axioms vertex_agreement_of_native
#print axioms vertex_first
#print axioms second_agreement
#print axioms second_complete
#print axioms through_second_iff_nonweak
end
end LogicUnity.CrossRepo.WilkenLocation
