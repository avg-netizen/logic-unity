import LogicUnity.CrossRepo.DotWilkenAckermannFirstCoverage
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenAckermannFirstComplete
open DotWilkenAckermannFirstCoverage
open DotWilkenAckermannFirstArithmetic DotWilkenAckermannFirstForward DotWilkenAckermannFirstLocation
open DotWilkenThirdDiagonalLocation DotWilkenThirdDiagonalBoundary
open DotWilkenThirdDiagonalRoom
open DeepTermCompare7 (sec_limit_range)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open DotWilkenAckermannFirstLocation DotWilkenAckermannFirstForward DotWilkenSuccessorOuterCell
open DotWilkenSuccessorOuterBadge DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open DotWilkenPostLimitVertexLocation DotWilkenLimitDiagonalRepaired
open DotWilkenMovingCoefficientRaw DotWilkenArbitraryBandClosed
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalRaw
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
open DotWilkenBridgePostDiagonalFan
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


open private limPart_eq_zero_of_lt_omega omega_dvd_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd limPart_le limPart_pos_of_omega_le from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)



theorem all_positive_host_iff_ternary_range {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (B : a<ackVertex) (CP : 0<c) (C : c<a) (D : δ<a) :
    ArbHost c R δ a ↔ a∈Set.range (ternaryPlane c δ) := by
  refine ⟨all_positive_forward_to_ack hR B.le,fun H=>?_⟩
  obtain ⟨j,J⟩ := H
  have H : a∈Set.range (ternaryPlane c δ) := ⟨j,J⟩
  have E : IsEps a := J ▸ ternaryPlane_eps c δ j
  have AH := (B.trans ackVertex_lt).le
  have T : a∈Set.range (ternaryTower c) := by
    rcases eq_zero_or_pos δ with Z|L
    · change a∈Set.range (veblenWith (ternaryTower c) δ) at H
      rwa [Z,veblenWith_zero] at H
    · exact ⟨a,by simpa only [veblenWith_zero] using (mem_range_veblenWith
        (ternary_tower_normal c) L.ne').1 H 0 L⟩
  obtain ⟨d,CD,DA,Dr,DN⟩ := highest_outer B E C T
  refine ⟨CP,C,D,AH,E,?_⟩
  rcases CD.eq_or_lt with Eq|L
  · subst d
    obtain ⟨m,i,DM,MA,IA,X⟩ := highest_inner E D H DN
    have Q := (exact_positive_ternary_coordinate hR CP (X.trans_lt B)
      (DA.trans_eq X.symm) (MA.trans_eq X.symm) (IA.trans_eq X.symm)).2
    rw [X] at Q
    exact ((arbMode_strict c a).monotone DM).trans_eq Q.symm
  · obtain ⟨m,i,_,MA,IA,X⟩ := highest_inner E (one_lt_of_eps E).pos
      (show a∈Set.range (ternaryPlane d 0) from by
        change a∈Set.range (veblenWith (ternaryTower d) 0); rwa [veblenWith_zero]) DN
    have Q := (exact_positive_ternary_coordinate hR (CP.trans L) (X.trans_lt B)
      (DA.trans_eq X.symm) (MA.trans_eq X.symm) (IA.trans_eq X.symm)).2
    rw [X] at Q
    have J : arbExp c a δ≤arbExp d a m := by
      calc
        _ ≤ movingExp a (c+1) := by
          rw [arbExp,moving_exp_succ]
          exact (add_le_add_iff_left _).2 (admOffset_lt E D).le
        _ ≤ movingExp a d := by
          rw [moving_exp_form,moving_exp_form]
          exact (add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt L) _)
        _ ≤ _ := le_self_add
    exact ((isNormal_opow one_lt_omega0).monotone J).trans_eq Q.symm

theorem all_diagonal_grid_below_ackermann {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (H : Diagonal R a) : GridAgreement R a := by
  obtain ⟨AH,E,Q⟩ := H
  have H0 : Diagonal R a := ⟨AH,E,Q⟩
  rcases below_high_classify hR AH E H0 (below_ackermann_small hR B E) with
    ⟨n,δ,D,M⟩|⟨c,δ,Cw,C,D,M⟩
  · have C : (((n+1:ℕ):O))<a := (natCast_lt_omega0 _).trans
      ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))
    have H' : ArbHost (((n+1:ℕ):O)) R δ a := ⟨(by simp),C,D,AH,E,
      (finite_outer_mode a δ n).trans_le M.ge⟩
    exact exact_grid_all_ternary_hosts hR B H'
  · exact exact_grid_all_ternary_hosts hR B ⟨omega0_pos.trans_le Cw,C,D,AH,E,M.ge⟩

#print axioms all_positive_host_iff_ternary_range
#print axioms all_diagonal_grid_below_ackermann
end
end LogicUnity.CrossRepo.DotWilkenAckermannFirstComplete
