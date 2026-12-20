import LogicUnity.CrossRepo.WilkenLocationPlane

/-!
# The repaired cap and local argument at each positive finite diagonal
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

theorem vertex_cap (n : ℕ) :
    let a := vertex (n+1)
    muBase 1 a=(ω:O)^(edge a (n+1)+1) := by
  intro a
  have E := vertex_eps (n+1)
  have D : ¬Order.IsSuccLimit (ω+((n+1:ℕ):O)) := by
    rw [Nat.cast_succ,←add_assoc]
    exact fun L=>(lt_irrefl _ (L.add_one_lt (lt_add_one _)))
  have h : V (ω^·) [ω+((n+1:ℕ):O),0] 0=a := (plane_V (n+1) 0 0).symm
  have H := ternary_veblen_wilken_mu_succ_finite
    (omega0_pos.trans_le le_self_add) D omega0_pos
    (h.trans_lt ((vertex_svo (n+1)).trans svo_lt_oneInf))
    ((small_coeff E (n+1)).trans_eq h.symm) ((one_lt_of_eps E).pos.trans_eq h.symm)
  rw [opow_add_one,edge_pow E]
  simpa only [h,zero_add,opow_one] using H

theorem vertex_lambda (n : ℕ) :
    let a := vertex (n+1)
    lambdaOp stdΩ (baseΩ a) a=a*edge a (n+1) := by
  intro a
  have E := vertex_eps (n+1)
  have P : 0<a := (one_lt_of_eps E).pos
  have B : a<oneInf stdΩ := (vertex_svo (n+1)).trans svo_lt_oneInf
  have AI : a < infOp 1 := by rwa [infOp_one]
  obtain ⟨AD,Z⟩ := plane_data (n:=n+1) (δ:=0) (i:=0)
    (B.trans (oneInf_lt stdLadder)) P P
  change argD stdΩ a=_ at AD
  change zetaDeg stdΩ a=_ at Z
  have N : argD stdΩ a≠0 := by
    rw [AD,add_zero]
    exact (mul_pos Ω₁_pos (mul_pos Ω₁_pos (omega0_pos.trans_le le_self_add))).ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have MU : muOp stdΩ (baseΩ a) a=(ω:O)^(edge a (n+1)+1) := by
    simpa only [muBase,baseΩ_one] using vertex_cap n
  have v : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) P.ne' (omega0_le_of_opow_self E)
  have W : (ω:O)∣edge a (n+1) :=
    dvd_add (dvd_mul_of_dvd_left v _) (dvd_mul_of_dvd_left v _)
  have C : chi (baseΩ a) (edge a (n+1))=1 := by
    rw [edge_succ,chi_add (baseLadder (.inr E)) _ P.ne']
    have J := (chi_Omega0 (Ω:=baseΩ a))
    rw [baseΩ_zero] at J
    exact J
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,Z,
    show logend 0=0 from by simp [logend],add_zero,MU,
    rhoOp_eq (k:=1) W (by rw [mu_log_pow,Nat.cast_one]),C,Nat.sub_self,Nat.cast_zero,add_zero,baseΩ_zero]

#print axioms vertex_cap
#print axioms vertex_lambda
end
end LogicUnity.CrossRepo.WilkenLocation
