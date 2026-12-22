import LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackCoverage
import LogicUnity.CrossRepo.WilkenIntervalGammaParameters
import LogicUnity.CrossRepo.WilkenIntervalBinaryRepair
import LogicUnity.CrossRepo.DotWilkenTernaryTerminalSquare
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenNonweakAgreementArithmetic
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



open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls


open RnTernaryVeblen (tveb sec tveb_eq_V)
open DotWilkenNonweakPhaseGrid (lowExp lowGridExp lowMode lowGrid)
open DotWilkenBridgePolyPhase (phase_power)
open WilkenInterval (finite_parameters)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenFinitePlanesWall (logend_one_add)
open DotWilkenBinaryPhaseGrid (binGridExp binMode binGrid)
open DotWilkenBinaryPhaseComplete (binary binary_eq)

theorem finite_coeff_lt {a : O} (E : IsEps a) (n : ℕ) : (n:O)<a :=
  (natCast_lt_omega0 n).trans ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))

theorem finite_parameters_exact (n : ℕ) {δ i : O} (B : tveb (n+1) δ i<towerID 1)
    (D : δ<tveb (n+1) δ i) (I : i<tveb (n+1) δ i) :
    let a := tveb (n+1) δ i
    muBase 1 a=lowMode n a δ ∧
      lambdaOp stdΩ (baseΩ a) a=a*(lowExp a n+δ)+logend i := by
  let a := tveb (n+1) δ i
  let m : O := ((n+1:ℕ):O)
  have E := RnTernaryVeblen.omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) (α:=δ) i
  have Mp : 0<m := by change (0:O)<((n+1:ℕ):O); exact_mod_cast Nat.succ_pos n
  have Ma : m<a := finite_coeff_lt E _
  have M0 : m<ω := natCast_lt_omega0 _
  have Ml : ¬IsSuccLimit m := fun L=>M0.not_ge (omega0_le_of_isSuccLimit L)
  have Inf : a<oneInf stdΩ := by
    simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf B.le
  have Eq : a=LogicUnity.CrossRepo.WilkenInterval.value [m,δ] i := tveb_eq_V _ _ _
  have H := finite_parameters (d:=m) Mp [] δ i (Eq ▸ Inf)
    (by intro c C; rcases List.mem_singleton.1 C with rfl; exact Eq ▸ Ma) (Eq ▸ D) (Eq ▸ I)
  simp only [List.cons_append,List.nil_append,←Eq] at H
  obtain ⟨⟨c,C,M⟩,Z⟩ := H
  have J : c=m := by simpa [lastNonzero,Mp.ne'] using C.symm
  subst c
  have F (y : O) : polyAt a [m] y=a*m+y := by simp [polyAt]
  have F2 : polyAt a [m,δ] 0=a*(a*m+δ) := by
    simp [polyAt,opow_add_one,mul_add,mul_assoc]
  refine ⟨?_,?_⟩
  · change muBase 1 a=(ω:O)^(polyAt a [m] (limPart δ)+
        ((if δ<ω ∧ ¬IsSuccLimit m then (1:ℕ) else 0):O)+δ%ω) at M
    rw [F] at M
    change muBase 1 a=lowMode n a δ
    rw [lowMode,lowGridExp,lowExp]
    rcases lt_or_ge δ ω with L|L
    · rw [if_pos ⟨L,Ml⟩,limPart_eq_zero_of_lt_omega L,add_zero,Nat.cast_one,
        Ordinal.mod_eq_of_lt L,add_assoc,one_add_eq_modeExp] at M
      exact M
    · rw [if_neg (fun Q=>L.not_gt Q.1),add_zero,add_assoc,limPart_add_mod] at M
      rw [modeExp,if_neg L.not_gt]
      exact M
  · change lambdaOp stdΩ (baseΩ a) a=polyAt a [m,δ] 0+logend i at Z
    exact Z.trans (congrArg (·+logend i) F2)

theorem finite_local {a δ r : O} (E : IsEps a) (H : a≤towerID 1)
    (n : ℕ) (D : δ<a) (R : r<a) :
    LocalValue a (a*(lowExp a n+δ)+r)
      (lowGrid n a δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total) := by
  let m : O := ((n+1:ℕ):O)
  let x := a*δ+r
  let v := a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total
  have AP := (one_lt_of_eps E).pos
  have X : x<a*a := by
    have L : x<a*(δ+1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    exact L.trans ((isNormal_mul_right AP).strictMono ((NativeMuFirstLevel.eps_limit E AP).add_one_lt D))
  have Z : x=0→v=0 := by
    intro J
    have T := add_eq_zero_iff.1 J
    have D0 := (mul_eq_zero.1 T.1).resolve_left AP.ne'
    change a*δ+(trackingPair [] (logend δ)).total+(trackingPair [] r).total=0
    rw [D0,T.2,mul_zero,show logend (0:O)=0 by simp [logend],empty_tracking_zero_total,add_zero,add_zero]
  have V := local_small_grid_tail E H D R
  have M : 0<m := by change (0:O)<((n+1:ℕ):O); exact_mod_cast Nat.succ_pos n
  have L : logend m=0 := by simpa only [m] using finite_logend (n+1)
  have W := local_squares_all E H (finite_coeff_lt E (n+1)) M X Z V
  rw [L,empty_tracking_zero_total,add_zero] at W
  have J : a*(lowExp a n+δ)+r=a*a*m+x := by rw [lowExp,mul_add,mul_assoc,add_assoc]
  rw [J]
  have Q : a*a*m+a+a*δ=lowGrid n a δ := by
    rw [lowGrid,lowGridExp,lowExp,←one_add_eq_modeExp,mul_assoc a a m,←mul_add_one,←mul_add,add_assoc]
  change LocalValue a (a*a*m+x) (a*a*m+a+v) at W
  simp only [v,←add_assoc] at W
  rw [Q] at W
  simpa only [Pair.total,add_assoc] using W

theorem finite_repaired (n : ℕ) {δ i : O} (B : tveb (n+1) δ i<towerID 1)
    (D : δ<tveb (n+1) δ i) (I : i<tveb (n+1) δ i) :
    let a := tveb (n+1) δ i
    muBase 1 a=lowMode n a δ ∧
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+lowGrid n a δ+
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := tveb (n+1) δ i
  have E := RnTernaryVeblen.omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) (α:=δ) i
  obtain ⟨M,L⟩ := finite_parameters_exact n B D I
  have P : 1<muBase 1 a := by
    rw [M,lowMode,lowGridExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,((modeExp_pos δ).trans_le le_add_self).ne'⟩
  refine ⟨M,?_⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+lowGrid n a δ+
    (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total
  rw [add_assoc,add_assoc]
  apply wall_of_local E B P
  intro s S X
  simpa only [add_assoc] using finite_local E B.le n D ((Wilken2021.logend_le_self _).trans_lt I) s S (X.trans L)

theorem binary_repaired' {δ i : O} (B : binary δ i<towerID 1)
    (D : δ<binary δ i) (I : i<binary δ i) :
    let a := binary δ i
    muBase 1 a=binMode 0 a δ ∧
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+binGrid 0 a δ+
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := binary δ i
  have D' := (one_add_eq_modeExp δ).trans_lt (modeExp_lt (DotWilkenBinaryPhaseComplete.binary_epsilon δ i) D)
  have P : (0:O)<1+δ := zero_lt_one.trans_le le_self_add
  rw [binary_eq] at B I D'
  obtain ⟨M,W⟩ := WilkenInterval.binary_repaired P D' I B
  change (muBase 1 a=binMode 0 a δ) ∧ _
  have J : veblen (1+δ) i=a := congrFun (binary_eq δ).symm i
  rw [J] at M W
  change muBase 1 a=(ω:O)^(1+δ) at M
  refine ⟨M.trans (congrArg ((ω:O)^·) (one_add_eq_modeExp δ)),?_⟩
  change (trackingPair [] a).total=_ at W
  rw [logend_one_add,one_add_eq_modeExp δ] at W
  simpa only [binGrid,binGridExp] using W

#print axioms finite_parameters_exact
#print axioms finite_local
#print axioms finite_repaired
#print axioms binary_repaired'
end
end LogicUnity.CrossRepo.DotWilkenNonweakAgreementArithmetic
