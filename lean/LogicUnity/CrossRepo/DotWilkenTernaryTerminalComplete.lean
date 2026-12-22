import LogicUnity.CrossRepo.DotWilkenTernaryTerminalNative
import LogicUnity.CrossRepo.WilkenIntervalGammaOmega
import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenTernaryTerminalComplete
open DotWilkenTernaryTerminalNative
open DotWilkenTernaryTerminalRepaired DotWilkenAckermannFirstCoverage
open DotWilkenSuccessorOuterBadge DotWilkenSuccessorOuterRank DotWilkenLimitInnerRank DotWilkenLimitInnerBadge
open DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalInfinity
open DotWilkenFinitePlanesWall (logend_one_add)
open DotWilkenTernaryTerminalSquare
open DotWilkenAckermannFirstArithmetic
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W40ReferencePolicy (reference_policy)
open DotWilkenBridgeMixedCapCNF
open HeightStopsTerminalCaps (nextEps_le_of_lt_eps)
open WilkenBridgeBelowBHOPriorElimination (repaired_singleton_grid_and_small_tail_uncond trackingPair_empty_total_lt_eps_of_le_BHO)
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



open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls



theorem matched_ternary_coordinate_of_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (H : Diagonal R a) :
    ∃ c δ i,0<c ∧ c<a ∧ δ<a ∧ i<a ∧ ternaryPlane c δ i=a := by
  obtain ⟨AH,E,Q⟩ := H
  have H0 : Diagonal R a := ⟨AH,E,Q⟩
  obtain ⟨c,δ,Host⟩ : ∃ c δ,ArbHost c R δ a := by
    rcases below_high_classify hR AH E H0 (below_ackermann_small hR B E) with
      ⟨n,δ,D,M⟩|⟨c,δ,Cw,C,D,M⟩
    · have C : (((n+1:ℕ):O))<a := (natCast_lt_omega0 _).trans
        ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))
      exact ⟨_,δ,(by simp),C,D,AH,E,(finite_outer_mode a δ n).trans_le M.ge⟩
    · exact ⟨c,δ,omega0_pos.trans_le Cw,C,D,AH,E,M.ge⟩
  obtain ⟨CP,CA,D,AH,E,Q⟩ := Host
  have H : ArbHost c R δ a := ⟨CP,CA,D,AH,E,Q⟩
  have F := all_positive_forward_to_ack hR B.le H
  have T : a∈Set.range (ternaryTower c) := by
    rcases eq_zero_or_pos δ with Z|L
    · change a∈Set.range (veblenWith (ternaryTower c) δ) at F
      rwa [Z,veblenWith_zero] at F
    · exact ⟨a,by simpa only [veblenWith_zero] using (mem_range_veblenWith
        (ternary_tower_normal c) L.ne').1 F 0 L⟩
  obtain ⟨d,CD,DA,Dr,DN⟩ := highest_outer B E CA T
  obtain ⟨m,i,_,MA,IA,X⟩ := highest_inner E (one_lt_of_eps E).pos
    (show a∈Set.range (ternaryPlane d 0) from by
      change a∈Set.range (veblenWith (ternaryTower d) 0); rwa [veblenWith_zero]) DN
  exact ⟨d,m,i,CP.trans_le CD,DA,MA,IA,X⟩

theorem diagonal_ternary_agreement_of_earlier_walls {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<ackVertex) (H : Diagonal R a) (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  obtain ⟨c,δ,i,CP,C,D,I,X⟩ := matched_ternary_coordinate_of_diagonal hR B H
  rw [←X] at B C D I Earlier ⊢
  have E := ternaryPlane_eps c δ i
  exact (ternary_agreement_iff_residuals hR CP B C D I).2
    (congrArg₂ (·+·) (Earlier _ (arbResid_lt E C D)) (Earlier _ ((Wilken2021.logend_le_self _).trans_lt I)))

theorem below_ack_iff_nondiagonal_walls {R : Rows} (hR : presents (·≤2) false R) :
    (∀ a<ackVertex,ExactWall a) ↔ ∀ a<ackVertex,¬Diagonal R a→ExactWall a := by
  refine ⟨fun F a B _=>F a B,?_⟩
  intro F a
  induction a using Ordinal.lt_wf.induction with
  | h a IH =>
    intro B
    by_cases D : Diagonal R a
    · exact (diagonal_ternary_agreement_of_earlier_walls hR B D
        (fun b BA=>IH b BA (BA.trans B))).2.2.2
    · exact F a B D


/-- The independently closed ordinary interval supplies both residuals
without any assumption on how high the ternary carrier is. -/
theorem ternary_agreement_of_gamma_fixed_residuals {R : Rows} (hR : presents (·≤2) false R)
    {c δ i : O} (CP : 0<c) (B : ternaryPlane c δ i<ackVertex)
    (C : c<ternaryPlane c δ i) (D : δ<ternaryPlane c δ i) (I : i<ternaryPlane c δ i)
    (X : arbResid c δ≤WilkenInterval.firstGammaFixed)
    (Y : logend i≤WilkenInterval.firstGammaFixed) :
    Agreement R (ternaryPlane c δ i) := by
  have W := WilkenInterval.through_gamma_fixed hR
  exact (ternary_agreement_iff_residuals hR CP B C D I).2
    (congrArg₂ (·+·) (W _ X).2.1 (W _ Y).2.1)

#print axioms ternary_agreement_of_gamma_fixed_residuals
#print axioms diagonal_ternary_agreement_of_earlier_walls
#print axioms below_ack_iff_nondiagonal_walls
end
end LogicUnity.CrossRepo.DotWilkenTernaryTerminalComplete
