import LogicUnity.CrossRepo.WilkenLocationAgreement
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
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

def limitBlock : WilkenLocation.Block where
  coeffs := [ω+ω,0]
  arg := Ω*(Ω*(ω+ω))
  f := V (ω^·) [ω+ω,0]
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (double_omega_below_epsilon svo_isEps).trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
    · exact Ω₁_pos
  nonzero := ⟨ω+ω,by simp,(omega0_pos.trans_le le_self_add).ne'⟩
  dvd := dvd_mul_right _ _
  eq_poly := by
    intro i
    simp [poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc]
  eq_V _ := rfl
  normal := FiniteArityVeblen.V_normal (isNormal_opow one_lt_omega0) (by simp) _
  eps i := base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans_le le_self_add) [0] i

theorem limit_arg_zeta :
    argD stdΩ limitVertex=Ω*(Ω*(ω+ω)) ∧ zetaDeg stdΩ limitVertex=0 := by
  have B : limitVertex<Ω := limitVertex_svo.trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
  have P := (one_lt_of_eps limitVertex_eps).pos
  have H := limitBlock.zeta_and_arg (i:=0) B (by
    change ∀ c∈([ω+ω,0] : List O),c<limitVertex
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact double_omega_below_epsilon limitVertex_eps
    · exact P) P
  change argD stdΩ limitVertex=_ ∧ zetaDeg stdΩ limitVertex=logend 0 at H
  simpa only [limitBlock,show logend 0=0 by simp [logend]] using H

theorem limit_lambda : lambdaOp stdΩ (baseΩ limitVertex) limitVertex=limitVertex*limitEdge limitVertex := by
  let a := limitVertex
  have E := limitVertex_eps
  have B : a<oneInf stdΩ := limitVertex_svo.trans svo_lt_oneInf
  have AI : a < infOp 1 := by rwa [infOp_one]
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have N : argD stdΩ a≠0 := by
    change argD stdΩ limitVertex≠0
    rw [limit_arg_zeta.1]
    exact (mul_pos Ω₁_pos (mul_pos Ω₁_pos (omega0_pos.trans_le le_self_add))).ne'
  have MU : muOp stdΩ (baseΩ a) a=(ω:O)^limitEdge a := by
    simpa only [muBase,baseΩ_one] using limitVertex_mu.trans (limit_edge_pow E).symm
  have v : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  have W : (ω:O)∣limitEdge a := dvd_mul_of_dvd_left v _
  change lambdaOp stdΩ (baseΩ a) a=a*limitEdge a
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,
    show zetaDeg stdΩ a=0 from limit_arg_zeta.2,add_zero,MU,
    rhoOp_eq (k:=0) W (by rw [Nat.cast_zero,add_zero,mu_log_pow]),Nat.zero_sub,Nat.cast_zero,add_zero,baseΩ_zero]

theorem limit_local {a : O} (E : IsEps a) (H : a≤towerID 1) :
    LocalValue a (a*limitEdge a) (a*(limitEdge a+1)+1) := by
  let d := a*(a*ω)
  have P : (ω:O)^(a+(a+1))=d := by rw [opow_add,opow_add_one,show (ω:O)^a=a from E]
  have dp : 0<d := mul_pos (one_lt_of_eps E).pos (mul_pos (one_lt_of_eps E).pos omega0_pos)
  have L : LocalValue a d (d+(a+1)) := fun s S X=>congrArg Pair.total (base_grid_pair E H s S X)
  have Bound : d+d<d*ω := by
    rw [←Ordinal.mul_two]
    exact (isNormal_mul_right dp).strictMono (natCast_lt_omega0 2)
  have F := LocalValue.head P dp Bound L L
  have DP : IsPrincipal (·+·) d := P ▸ isPrincipal_add_omega0_opow _
  have T : a+1<d := by
    have C : a+1<a*ω := by
      calc
        a+1<a+a := (add_lt_add_iff_left _).2 (one_lt_of_eps E)
        _=a*2 := (Ordinal.mul_two _).symm
        _<a*ω := (isNormal_mul_right (one_lt_of_eps E).pos).strictMono (natCast_lt_omega0 2)
    exact C.trans_le ((one_mul (a*ω)).symm.trans_le (mul_le_mul_left (one_lt_of_eps E).le _))
  rw [add_assoc d (a+1) (d+(a+1)),←add_assoc (a+1) d (a+1),DP.add_eq_right T,
    ←add_assoc d d (a+1)] at F
  rw [mul_add_one,limitEdge,mul_add a ω ω,mul_add a (a*ω) (a*ω),add_assoc]
  exact F

theorem limit_repaired_wall :
    (trackingPair [] limitVertex).total=
      fixedOps.nu [limitVertex] (muBase 1 limitVertex)+limitVertex*(limitEdge limitVertex+1)+1 := by
  let a := limitVertex
  have E := limitVertex_eps
  have B := limitVertex_lt.trans_eq HeightChainUpper.host
  have Lo : 1<muBase 1 a := by
    change 1<muBase 1 limitVertex
    rw [limitVertex_mu,←limit_edge_pow E]
    exact one_lt_opow.2 ⟨one_lt_omega0,(limit_edge_isSuccLimit E).pos.ne'⟩
  rw [add_assoc]
  exact wall_of_local E B Lo (fun s S X=>limit_local E B.le s S (X.trans limit_lambda))

#print axioms limit_lambda
#print axioms limit_local
#print axioms limit_repaired_wall
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
