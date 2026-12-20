import LogicUnity.CrossRepo.WilkenLocationLocal

/-!
# Exact agreement test at arbitrary diagonal carriers below the second threshold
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
noncomputable section
set_option maxHeartbeats 6000000

theorem wall_iff_grid {R : Rows} {a : O} (g : GridAgreement R a) :
    Agreement R a ↔ ExactWall a :=
  ⟨fun h=>h.2.2.2,fun h=>⟨g.1,g.2.1,g.2.2,h⟩⟩

theorem interior_agreement_iff {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : postBranch δ i<second) (I : i<postBranch δ i) :
    Agreement R (postBranch δ i) ↔
      lhVal (logend δ)+lhVal (logend i)=
        (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := postBranch δ i
  have H := (post_through_second hR δ (interior_lt B) a B.le).2 ⟨i,rfl⟩
  have G := diagonal_grid hR B (diagonal_of_host H)
  obtain ⟨M,L⟩ := interior_native hR B I
  have A0 := B.trans (second_bound.trans (nativeChainIndex_lt_A 1))
  have Y := lhVal_add ((logend_le_self δ).trans_lt (H.1.trans A0))
    ((logend_le_self i).trans_lt (I.trans A0))
  rw [wall_iff_grid G,ExactWall,L,crest,interior_wall B I,←G.2.1,←G.2.2 _ le_rfl,M,Y]
  rw [add_assoc _ (trackingPair [] (logend δ)).total]
  exact add_right_inj _

theorem interior_of_residuals {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : postBranch δ i<second) (I : i<postBranch δ i)
    (D : ExactWall (logend δ)) (J : ExactWall (logend i)) :
    Agreement R (postBranch δ i) :=
  (interior_agreement_iff hR B I).2 (congrArg₂ (·+·) D J)

theorem diagonal_agreement {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<second) (D : Diagonal R a)
    (earlier : ∀ b<a,ExactWall b) : Agreement R a := by
  obtain ⟨δ,L,i,I,rfl⟩ := post_coordinates hR B D
  exact interior_of_residuals hR B I (earlier _ ((logend_le_self _).trans_lt L))
    (earlier _ ((logend_le_self _).trans_lt I))

theorem all_diagonals_iff {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a<second,Diagonal R a→Agreement R a) ↔ ∀ a<second,ExactWall a := by
  refine ⟨fun H=>(all_landmarks_iff hR).1 ?_,fun H a B D=>
    (wall_iff_grid (diagonal_grid hR B D)).2 (H a B)⟩
  intro δ _ D
  rw [postTransfiniteLandmark,←post_eq_V]
  exact H _ (landmark_lt D) (diagonal_of_host (locate hR D).1)

#print axioms wall_iff_grid
#print axioms interior_agreement_iff
#print axioms interior_of_residuals
#print axioms diagonal_agreement
#print axioms all_diagonals_iff
end
end LogicUnity.CrossRepo.WilkenLocation
