import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeGeometry
import LogicUnity.CrossRepo.DotWilkenAckermannEndpointExact
import LogicUnity.CrossRepo.DotWilkenAckermannEndpointRaw
import LogicUnity.CrossRepo.DotWilkenPostLimitVertexCarry
import LogicUnity.CrossRepo.WilkenIntervalGammaOmega
import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRead
open DotWilkenAckermannEndpointRaw
open WilkenBridgeFiniteArityNativeLower (ackermann_native_lower)
open DotWilkenPostLimitVertexCarry DotWilkenLimitDiagonalReflect DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientRead DotWilkenMovingCoefficientCaps DotWilkenMovingCoefficientRaw
open DotWilkenThirdDiagonalBoundary DotWilkenThirdDiagonalForward
open RelativeBelowEpsilon (belowRelEps_of_lt_nextEps has_below_nextEps)
open NativeMuFirstLevel (nextEps_spec)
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
open Wilken2021W22Witness hiding A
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






open DotWilkenAckermannEndpointExact (ackQ ackPeak ack_cap_previous)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge


open DotWilkenQuaternaryCubeGeometry
open DotWilkenAckermannEndpointRaw (DoubleGrid double_grid_support pre_ack_grid_wall_bound)
open DotWilkenAckermannEndpointExact (raw_ack_aligned)

theorem cube_grid_index_lower {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Q : ξ≤muVal R a) (J : DoubleGrid R (nuVal R a ξ) q) :
    ∃ j, q=nuVal R a ξ+kappaVal R a*j ∧ ackExp a+2≤j := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  obtain ⟨⟨s,p,t,C,S,PT,TQ,RP,RT,RQ,_⟩,RZ⟩ := J
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  have QB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RZ
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨k,Kq⟩ := on_grid KP VD QB.2 (in_bar_lower QB.1)
  obtain ⟨d,Dg,DI⟩ := chain_grid hR AA E Q C
  have DI' : d < i := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (Dg.symm.trans_lt (S.trans_eq I)))
  have IJ : i < j := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (I.symm.trans_lt (PT.trans_eq J)))
  have JK : j < k := (mul_lt_mul_iff_right₀ KP).1
    ((add_lt_add_iff_left _).1 (J.symm.trans_lt (TQ.trans_eq Kq)))
  have I0 : diagonalExp a ≤ i := by rw [←edge_one]; exact DI.le.trans DI'.le
  have U : i+2≤k := by
    rw [←show (1:O)+1=2 by norm_num,←add_assoc]
    exact (add_le_add (add_one_le_of_lt IJ) (le_rfl : (1:O)≤1)).trans (add_one_le_of_lt JK)
  refine ⟨k,Kq,?_⟩
  have I1 : ackExp a ≤ i := le_of_not_gt fun S=>by
    have GB : v+kappaVal R a*k+kappaVal R 0∈blockJBar R a ξ := by
      rw [kappaVal_zero hR,add_zero,←Kq]
      exact QB.1
    have G := (native_grid_to_residual hR AA E Q (i:=i) (j:=k) DI'.bot_lt
      (kappaVal_strictMono hR a1.pos AA) GB).1.1
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero,←I,←Kq] at G
    have Z := pre_ack_grid_wall_bound E I0 S _ (G RQ)
    rw [add_assoc,show (1:O)+1=2 by norm_num] at Z
    exact ((mul_le_mul_right U a)).not_gt Z
  exact (add_le_add I1 (le_rfl : (2:O)≤2)).trans U

theorem cube_grid_exact {R : Rows} (hR : presents (·≤2) false R)
    {a ξ q : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=ackQ a) (Q : ξ≤muVal R a) (J : DoubleGrid R (nuVal R a ξ) q) :
    ξ=muVal R a ∧ q=ackPeak R a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨k,F,L⟩ := cube_grid_index_lower hR AH E Q J
  have Qb := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 J.2
  have X : ξ=muVal R a := by
    by_contra! Z
    have T := Q.lt_of_ne Z
    have H : q<nuVal R a (ξ+1) := by
      have ZB := Qb.1
      rw [blockJBar,if_pos T] at ZB
      exact ZB.2
    have U : nuVal R a (ξ+1)≤nuVal R a ξ+a*(ackExp a+2) := by
      rcases eq_zero_or_pos ξ with rfl|P
      · have Z := lh2_nuVal_zero hR a1 AA ai
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai T,Z,nuVal_zero hR a1 AA ai,K]
        have W : a*1≤a*(ackExp a+2) := mul_le_mul_right (one_le_iff_pos.2 ((zero_lt_two : (0:O)<2).trans_le le_add_self)) a
        rw [mul_one] at W
        exact (add_le_add_iff_left _).2 W
      rw [←nuWidth_endpoint hR AA E T]
      exact (add_le_add_iff_left _).2 (earlier_cube_bar_width hR AH E M P T)
    rw [F,K] at H
    exact (U.trans ((add_le_add_iff_left _).2 (mul_le_mul_right L a))).not_gt H
  have H : q≤lhVal a := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,Qb.1⟩).2
  obtain ⟨r,R0,W⟩ := cube_terminal_geometry hR AH E M
  rw [X,M,K] at F
  have Lo : ackPeak R a≤q := by
    rw [F,ackPeak]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right L a)
  have Hi : q≤ackPeak R a := by
    have S : q<ackPeak R a+a := H.trans_lt (W.trans_lt ((add_lt_add_iff_left _).2 R0))
    rw [F,ackPeak,add_assoc,←mul_add_one] at S
    have Z := (mul_lt_mul_iff_right₀ a1.pos).1 ((add_lt_add_iff_left _).1 S)
    rw [F,ackPeak]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (Order.lt_add_one_iff.1 Z) a)
  exact ⟨X,Hi.antisymm Lo⟩

theorem cube_peak_realize {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ackQ a≤muVal R a) :
    DoubleGrid R (nuVal R a (ackQ a)) (ackPeak R a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let g := ackExp a
  let ξ := ackQ a
  let v := nuVal R a ξ
  let p := v+a*g
  let t := v+a*(g+1)
  let q := ackPeak R a
  let s := v+a*(edge a 1+1)
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have W := ack_cap_previous hR AA E Q
  have Strict (H : ξ<muVal R a) : q<nuVal R a (ξ+1) := by
    have P := (powerCap_succ hR AA E H).trans (congrArg (·+a) W)
    have Wn : nuWidth R a ξ=a*(g+2)+a := by
      change nuWidth R a ((ω:O)^(g+1))=_
      rw [←powerWidthIdx_mul hR AA E H,K]
      exact P
    have D := (nuWidth_endpoint hR AA E H)
    rw [Wn,←add_assoc] at D
    exact (lt_add_of_pos_right q a1.pos).trans_eq D
  have B : q∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with L|L
    · rw [if_pos L]
      exact ⟨le_self_add,Strict L⟩
    · rw [if_neg L.not_lt]
      obtain ⟨r,RA,Rb⟩ := terminal_succ_cap hR AA E L
      have Lo : a*(g+2)≤terminalCap R a (g+1) := by rw [Rb,W]; exact le_self_add
      have H : a*(g+2)≤lowerChart R a v (lhVal a) := by
        change a*(g+2)≤lowerChart R a (nuVal R a ((ω:O)^(g+1))) (lhVal a)
        exact Lo
      have H' := (chart_adjunction hR AA E V.1.2).2 H
      rw [←add_zero (a*(g+2)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at H'
      exact ⟨le_self_add,H'⟩
  have Lim : IsSuccLimit g := by
    change IsSuccLimit (ackExp a)
    rw [ackExp,←moving_exp_self E]
    exact moving_exp_limit E a
  have S0 : edge a 1+1<g := by
    rw [edge_one]; exact Lim.add_one_lt (diagonal_before_ack_exp E)
  have SP : s<p := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono S0)
  have PT : p<t := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one g))
  have TQ : t<q := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
    ((add_lt_add_iff_left _).2 (by norm_num : (1:O)<2)))
  have C : CarryChain R v 0 s :=
    chain_in_bar hR AH E Q 0 (bar_bounds B le_self_add (SP.trans (PT.trans TQ)).le)
  have Va : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have RT (j : O) (L : v+a*j≤q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add L,by rw [K]; exact dvd_add Va (dvd_mul_right _ _)⟩
  have RP : R 1 p q := by
    have B' : v+kappaVal R a*(g+2)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have M := (native_grid_to_residual hR AA E Q (i:=g) (j:=g+2) (mul_pos a1.pos a1.pos)
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero] at M
    exact (by simpa only [K,p,q,ackPeak] using M (raw_ack_aligned E).2.1)
  exact ⟨⟨s,p,t,C,SP,PT,TQ,RT _ (PT.trans TQ).le,RT _ TQ.le,RP,
    bar_rowone hR a1 AA ai Q B⟩,RT _ le_rfl⟩

#print axioms cube_grid_index_lower
#print axioms cube_grid_exact
#print axioms cube_peak_realize
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRead
