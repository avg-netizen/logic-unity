import LogicUnity.CrossRepo.DotWilkenPostLimitVertexExact
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenPostLimitVertexRepaired
open DotWilkenPostLimitVertexLocation DotWilkenPostLimitVertexExact DotWilkenLimitDiagonalRepaired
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

def postBlock : WilkenLocation.Block where
  coeffs := [ω+ω+1,0]
  arg := Ω*(Ω*(ω+ω+1))
  f := V (ω^·) [ω+ω+1,0]
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact ((NativeMuFirstLevel.eps_limit svo_isEps (one_lt_of_eps svo_isEps).pos).add_one_lt (double_omega_below_epsilon svo_isEps)).trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
    · exact Ω₁_pos
  nonzero := ⟨ω+ω+1,by simp,(lt_add_one (ω+ω)).bot_lt.ne'⟩
  dvd := dvd_mul_right _ _
  eq_poly := by
    intro i
    simp [poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc]
  eq_V _ := rfl
  normal := FiniteArityVeblen.V_normal (isNormal_opow one_lt_omega0) (by simp) _
  eps i := base_fixes (isNormal_opow one_lt_omega0) (by simp) (lt_add_one (ω+ω)).bot_lt [0] i

theorem post_arg_zeta :
    argD stdΩ postLimitVertex=Ω*(Ω*(ω+ω+1)) ∧ zetaDeg stdΩ postLimitVertex=0 := by
  have B : postLimitVertex<Ω := postLimitVertex_svo.trans (svo_lt_oneInf.trans (oneInf_lt stdLadder))
  have P := (one_lt_of_eps postLimitVertex_eps).pos
  have H := postBlock.zeta_and_arg (i:=0) B (by
    change ∀ c∈([ω+ω+1,0] : List O),c<postLimitVertex
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (NativeMuFirstLevel.eps_limit postLimitVertex_eps P).add_one_lt (double_omega_below_epsilon postLimitVertex_eps)
    · exact P) P
  change argD stdΩ postLimitVertex=_ ∧ zetaDeg stdΩ postLimitVertex=logend 0 at H
  simpa only [postBlock,show logend 0=0 by simp [logend]] using H

theorem post_lambda : lambdaOp stdΩ (baseΩ postLimitVertex) postLimitVertex=postLimitVertex*postExp postLimitVertex := by
  let a := postLimitVertex
  have E := postLimitVertex_eps
  have B : a<oneInf stdΩ := postLimitVertex_svo.trans svo_lt_oneInf
  have AI : a < infOp 1 := by rwa [infOp_one]
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have N : argD stdΩ a≠0 := by
    change argD stdΩ postLimitVertex≠0
    rw [post_arg_zeta.1]
    exact (mul_pos Ω₁_pos (mul_pos Ω₁_pos (lt_add_one (ω+ω)).bot_lt)).ne'
  have Cap : muBase 1 a=postQ a := by
    rw [postQ,opow_add_one,postExp,moving_threshold E,←add_assoc]
    exact postLimitVertex_mu
  have MU : muOp stdΩ (baseΩ a) a=(ω:O)^(postExp a+1) := by
    simpa only [muBase,baseΩ_one,postQ] using Cap
  have v : (ω:O)∣a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  have W : (ω:O)∣postExp a := dvd_mul_of_dvd_left v _
  have C : chi (baseΩ a) (postExp a)=1 := by
    rw [postExp,moving_exp_succ,chi_add (baseLadder (.inr E)) _ (one_lt_of_eps E).pos.ne']
    have J := (chi_Omega0 (Ω:=baseΩ a))
    rwa [baseΩ_zero] at J
  change lambdaOp stdΩ (baseΩ a) a=a*postExp a
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2,
    show zetaDeg stdΩ a=0 from post_arg_zeta.2,add_zero,MU,
    rhoOp_eq (k:=1) W (by rw [mu_log_pow,Nat.cast_one]),C,Nat.sub_self,Nat.cast_zero,add_zero,baseΩ_zero]


theorem post_local {a : O} (E : IsEps a) (H : a≤towerID 1) :
    LocalValue a (a*postExp a) (a*(postExp a+1)) := by
  let d := a*(a*ω)
  let s := a*a
  have a1 := one_lt_of_eps E
  have DP : 0<d := mul_pos a1.pos (mul_pos a1.pos omega0_pos)
  have SP : 0<s := mul_pos a1.pos a1.pos
  have S : s<d := by
    change a*a<a*(a*ω)
    exact (isNormal_mul_right a1.pos).strictMono ((mul_one a).symm.trans_lt
      ((isNormal_mul_right a1.pos).strictMono one_lt_omega0))
  have P : (ω:O)^(a+(a+1))=d := by rw [opow_add,opow_add_one,show (ω:O)^a=a from E]
  have PD : IsPrincipal (·+·) d := P ▸ isPrincipal_add_omega0_opow _
  have PS : IsPrincipal (·+·) s := by change IsPrincipal (·+·) (a*a); rw [←square_principal E]; exact isPrincipal_add_omega0_opow _
  have L : LocalValue a d (d+(a+1)) := fun s S X=>congrArg Pair.total (base_grid_pair E H s S X)
  have R : LocalValue a s (s+a) := relative_diagonal_principal_tracking_total E H
  have DA : a+1<d := (square_gap E).trans S
  have SA : a+1<s := square_gap E
  have U := LocalValue.head P SP (add_small_lt_omega_mul S) L R
  rw [add_assoc d (a+1) (s+a),←add_assoc (a+1) s a,PS.add_eq_right SA] at U
  have Bound : d+(d+s)<d*ω := by
    rw [←add_assoc,←Ordinal.mul_two]
    have B : d*2+s<d*2+d := (add_lt_add_iff_left _).2 S
    rw [←mul_add_one] at B
    exact B.trans ((isNormal_mul_right DP).strictMono (show (2:O)+1<ω from by
      exact_mod_cast (natCast_lt_omega0 3)))
  have T := LocalValue.head P (DP.trans_le le_self_add) Bound L U
  rw [add_assoc d (a+1) (d+(s+a)),←add_assoc (a+1) d (s+a),PD.add_eq_right DA] at T
  rw [postExp,moving_exp_succ,show movingExp a ω=limitEdge a from rfl,mul_add_one,mul_add,limitEdge,
    mul_add a ω ω,mul_add a (a*ω) (a*ω)]
  change LocalValue a (d+d+s) (d+d+s+a)
  simpa only [add_assoc] using T

theorem post_repaired_wall :
    (trackingPair [] postLimitVertex).total=
      fixedOps.nu [postLimitVertex] (muBase 1 postLimitVertex)+postLimitVertex*(postExp postLimitVertex+1) := by
  let a := postLimitVertex
  have E := postLimitVertex_eps
  have B := postLimitVertex_lt.trans_eq HeightChainUpper.host
  have Lo : 1<muBase 1 a := by
    change 1<muBase 1 postLimitVertex
    rw [postLimitVertex_mu]
    let x := postLimitVertex^(ω+ω+1)
    have L : 1<x := one_lt_opow.2 ⟨one_lt_of_eps E,(lt_add_one _).bot_lt.ne'⟩
    exact L.trans_le ((mul_one x).symm.trans_le (mul_le_mul_right one_lt_omega0.le x))
  exact wall_of_local E B Lo (fun s S X=>post_local E B.le s S (X.trans post_lambda))

theorem post_limit_agreement {R : Rows} (hR : presents (·≤2) false R) :
    Agreement R postLimitVertex := by
  let a := postLimitVertex
  obtain ⟨M,W⟩ := post_limit_native_exact hR
  have Cap : muBase 1 a=postQ a := by
    rw [postQ,opow_add_one,postExp,moving_threshold postLimitVertex_eps,←add_assoc]
    exact postLimitVertex_mu
  have G := grid_of_cap hR postLimitVertex_lt postLimitVertex_eps (M.trans Cap.symm)
  rw [wall_iff_grid G,ExactWall,W,postPeak,post_repaired_wall,Cap,←G.2.2 _ (M.symm ▸ le_rfl)]

#print axioms post_lambda
#print axioms post_repaired_wall
#print axioms post_limit_agreement
end
end LogicUnity.CrossRepo.DotWilkenPostLimitVertexRepaired
