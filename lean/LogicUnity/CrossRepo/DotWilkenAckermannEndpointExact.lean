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

namespace LogicUnity.CrossRepo.DotWilkenAckermannEndpointExact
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





def ackQ (a : O) : O := (ω:O)^(ackExp a+1)

def ackPeak (R : Rows) (a : O) : O := nuVal R a (ackQ a)+a*(ackExp a+2)

theorem ackQ_eq {a : O} (E : IsEps a) : ackQ a=a^a*ω := by
  rw [ackQ,opow_add_one]
  rw [ackExp,←moving_exp_self E,high_power_eq E]

theorem raw_ack_aligned {a : O} (E : IsEps a) :
    let g := ackExp a
    relativeWallIndex a (a*g)=a*(g+2) ∧ ReachWall (rel1 a) (a*g) (a*(g+2)) := by
  obtain ⟨K,W,R⟩ := raw_ack_cube E
  rw [←mul_add] at W R
  exact ⟨W,R⟩

theorem ack_cap_previous {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a)
    (Q : ackQ a≤muVal R a) :
    powerCap R a (ackExp a)=a*(ackExp a+2) := by
  have L : IsSuccLimit (ackExp a) := by rw [ackExp,←moving_exp_self E]; exact moving_exp_limit E a
  have N : (ω:O)^ackExp a<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Q
  have W := (raw_ack_aligned E).1
  have Z : ∃ j,relativeWallIndex a (a*ackExp a)=a*(j+1) :=
    ⟨ackExp a+1,by rw [W,add_assoc,show (1:O)+1=2 by norm_num]⟩
  exact ((nonterminal_limit_cap_exact hR AA E L N).1 Z).trans W

theorem ack_peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ackQ a≤muVal R a) :
    (∃ x,0<x ∧ DoubleGrid R x (ackPeak R a)) ∧ ackPeak R a≤lhVal a ∧
      (ackQ a<muVal R a→ackPeak R a<lhVal a) := by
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
  exact ⟨⟨v,VP,⟨s,p,t,C,SP,PT,TQ,RT _ (PT.trans TQ).le,RT _ TQ.le,RP,
    bar_rowone hR a1 AA ai Q B⟩,RT _ le_rfl⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Strict I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem ack_native_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R ackVertex=ackQ ackVertex ∧ lhVal ackVertex=ackPeak R ackVertex := by
  let a := ackVertex
  have AH := ackVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := ackVertex_eps
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Q : ackQ a≤muVal R a := (ackQ_eq E).trans_le (ackermann_native_lower hR AH.le)
  obtain ⟨P,TL,Strict⟩ := ack_peak_witness hR AH.le E Q
  have Reach : R 1 a (lhVal a) := by
    have G := (kappaVal_spec hR AA).2.1.1
    change R 1 (kappaVal R a) (lhVal a) at G
    rwa [K] at G
  have No : ¬ackPeak R a<lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_double_grid hR Reach T P
    obtain ⟨b,BT,H⟩ := double_grid_forces_high hR (TA.trans AH) X J
    exact (BT.trans TA).not_ge ((first_ackermann hR).2 H)
  exact ⟨(le_of_not_gt (fun H=>No (Strict H))).antisymm Q,(le_of_not_gt No).antisymm TL⟩

#print axioms ack_peak_witness
#print axioms ack_native_exact
end
end LogicUnity.CrossRepo.DotWilkenAckermannEndpointExact
