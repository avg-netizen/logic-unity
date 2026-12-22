import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeFull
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

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalEndpoint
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


open DotWilkenQuaternaryCubeArithmetic DotWilkenQuaternaryCubeLocation DotWilkenQuaternaryCubeComplete
open DotWilkenQuaternaryCubeRead
open FiniteArityVeblen (V base_fixes)
open RnTernaryVeblen (F F_normal F_pos)
open DotWilkenAckermannEndpointRaw (double_grid_read)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open FiniteArityVeblen (V_lt_svo)
open WilkenBridgeFiniteArityVeblenMu (svo_isEps)
open RnSerialCalibration (rows2_rows1)
open WilkenLocation (Agreement ExactWall grid_of_cap)
open WilkenLocation (wall_iff_grid)

def nextVertex : O := deriv cubeFamily 0

theorem nextVertex_eq : nextVertex=V F [1,0,1] 0 := (cube_next_eq 0).symm

theorem nextVertex_eps : IsEps nextVertex :=
  nextVertex_eq.symm ▸ base_fixes F_normal F_pos one_pos [0,1] 0

theorem nextVertex_svo : nextVertex<smallVeblenOrdinal := by
  rw [nextVertex_eq]
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl)
    · exact one_lt_of_eps svo_isEps
    · exact (one_lt_of_eps svo_isEps).pos
    · exact one_lt_of_eps svo_isEps
  · exact (one_lt_of_eps svo_isEps).pos

theorem nextVertex_lt : nextVertex<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact nextVertex_svo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

def nextQ (a : O) : O := (ω:O)^(ackExp a+2)
def nextPeak (R : Rows) (a : O) : O := nuVal R a (nextQ a)+a*(ackExp a+3)

theorem nextQ_eq (a : O) : nextQ a=(ω:O)^((ackExp a+1)+1) := by
  rw [nextQ,add_assoc,show (1:O)+1=2 by norm_num]

theorem nextVertex_min {a : O} (M : a∈Set.range (deriv cubeFamily)) :
    nextVertex≤a := by
  obtain ⟨i,rfl⟩ := M
  exact (isNormal_deriv cubeFamily).monotone zero_le

theorem next_width_previous {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (H : nextQ a≤muVal R a) :
    powerCap R a (ackExp a+1)=a*(ackExp a+3) := by
  have Q : ackQ a<muVal R a := by
    rw [nextQ_eq] at H
    exact ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (ackExp a+1))).trans_le H
  rw [powerCap_succ hR AA E Q,ack_cap_previous hR AA E Q.le,←mul_add_one,add_assoc,
    show (2:O)+1=3 by norm_num]

theorem cube_double_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (B : nuVal R a ξ+a*(ackExp a+2)∈blockJBar R a ξ) :
    DoubleGrid R (nuVal R a ξ) (nuVal R a ξ+a*(ackExp a+2)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let g := ackExp a
  let v := nuVal R a ξ
  let p := v+a*g
  let t := v+a*(g+1)
  let q := v+a*(g+2)
  let s := v+a*(edge a 1+1)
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
  have Va : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have RT (j : O) (L : v+a*j≤q) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds B le_self_add L,by rw [K]; exact dvd_add Va (dvd_mul_right _ _)⟩
  have RP : R 1 p q := by
    have B' : v+kappaVal R a*(g+2)+kappaVal R 0∈blockJBar R a ξ := by
      rw [K,kappaVal_zero hR,add_zero]; exact B
    have M := (native_grid_to_residual hR AA E Q (i:=g) (j:=g+2) (mul_pos a1.pos a1.pos)
      (kappaVal_strictMono hR a1.pos AA) B').1.2
    rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,add_zero] at M
    exact (by simpa only [K,p,q] using M (raw_ack_aligned E).2.1)
  exact ⟨⟨s,p,t,C,SP,PT,TQ,RT _ (PT.trans TQ).le,RT _ TQ.le,RP,
    bar_rowone hR a1 AA ai Q B⟩,RT _ le_rfl⟩


def CubePlus (R : Rows) (x q : O) : Prop :=
  ∃ p,p<q ∧ DoubleGrid R x p ∧ R 2 x q

theorem cubePlus_support {R : Rows} {x q : O} (P : CubePlus R x q) :
    ∃ U : Finset O,x∈U ∧ q∈U ∧ (∀ u∈U,x≤u ∧ u≤q) ∧
    ∀ f : O→O,IsCovering R U f → CubePlus R (f x) (f q) := by
  obtain ⟨p,P,D,T⟩ := P
  obtain ⟨U,X,L,B,M⟩ := double_grid_support D
  have J {y} (H : y∈U) : y∈insert q U := Finset.mem_insert_of_mem H
  have Q : q∈insert q U := Finset.mem_insert_self _ _
  refine ⟨insert q U,J X,Q,?_,?_⟩
  · intro u V
    rcases Finset.mem_insert.1 V with rfl|V
    · exact ⟨(B x X).2.trans P.le,le_rfl⟩
    · exact ⟨(B u V).1,(B u V).2.trans P.le⟩
  · intro f F
    exact ⟨f p,F.1 _ (J L) _ Q P,M f ⟨(fun x X y Y Z=>F.1 x (J X) y (J Y) Z),
      (fun x X y Y Z=>F.2.1 x (J X) y (J Y) Z),
      (fun x X y Y Z=>F.2.2 x (J X) y (J Y) Z)⟩,F.2.2 _ (J X) _ Q T⟩

theorem reflect_cubePlus {R : Rows} (hR : presents (·≤2) false R)
    {a q L : O} (H : R 1 a L) (T : q<L) (P : ∃ x,0<x ∧ CubePlus R x q) :
    ∃ t<a,∃ x,0<x ∧ CubePlus R x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := cubePlus_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

theorem cubePlus_forces_next {R : Rows} (hR : presents (·≤2) false R)
    {x q : O} (QH : q<nativeChainIndex 1) (X : 0<x) (P : CubePlus R x q) :
    ∃ a<q,a∈Set.range (deriv cubeFamily) := by
  have P0 := P
  obtain ⟨p,PT,Double,Rq⟩ := P
  obtain ⟨⟨s,u,t,C,SU,UT,TP,_,_,_,Rx⟩,_⟩ := Double
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SU.trans (UT.trans (TP.trans PT))).le) (rows2_rows1 hR Rq)
  let a := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R a ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  obtain ⟨D,DX,DT,Bounds,Map⟩ := cubePlus_support P0
  have P' : CubePlus R v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨r,R0,J,T⟩ := P'
  have High := double_grid_read hR AH E Cut W.admitted J
  have HC := (high_iff_cube_host hR AH).1 High
  have Next : ackQ a<muVal R a := by
    rcases HC.2.2.lt_or_eq with U|U
    · exact U
    obtain ⟨Xi,V⟩ := cube_grid_exact hR AH E U.symm W.admitted J
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    have B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai W.admitted).1 T
    obtain ⟨j,Lj⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai W.admitted).2.1 B.2 (in_bar_lower B.1)
    rw [Xi,←U,K] at Lj
    have J0 : ackExp a+2<j := by
      rw [V,Lj,ackPeak] at R0
      exact (mul_lt_mul_iff_right₀ a1.pos).1 ((add_lt_add_iff_left _).1 R0)
    obtain ⟨s,S,H⟩ := cube_terminal_geometry hR AH E U.symm
    have L : q-k<ackPeak R a+a := W.endpoint.trans_lt (H.trans_lt ((add_lt_add_iff_left _).2 S))
    have G : ackPeak R a+a≤q-k := by
      rw [Lj,ackPeak,add_assoc,←mul_add_one]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt J0) a)
    exact (L.not_ge G).elim
  exact ⟨a,W.base_lt,(cube_overshoot_iff_next_family hR AH).1 ⟨HC,Next⟩⟩

theorem next_peak_witness {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : nextQ a≤muVal R a) :
    (∃ x,0<x ∧ CubePlus R x (nextPeak R a)) ∧ nextPeak R a≤lhVal a ∧
      (nextQ a<muVal R a→nextPeak R a<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := nextQ a
  let v := nuVal R a ξ
  let q := nextPeak R a
  let p := v+a*(ackExp a+2)
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have VP : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have W := next_width_previous hR AA E Q
  have Strict (H : ξ<muVal R a) : q<nuVal R a (ξ+1) := by
    have P := (powerCap_succ hR AA E (η:=ackExp a+1) (by rwa [←nextQ_eq])).trans (congrArg (·+a) W)
    have Wn : nuWidth R a ξ=a*(ackExp a+3)+a := by
      rw [show ξ=(ω:O)^((ackExp a+1)+1) from nextQ_eq a,←powerWidthIdx_mul hR AA E, K]
      exact P
      rwa [←nextQ_eq]
    have D := nuWidth_endpoint hR AA E H
    rw [Wn,←add_assoc] at D
    exact (lt_add_of_pos_right q a1.pos).trans_eq D
  have B : q∈blockJBar R a ξ := by
    unfold blockJBar
    rcases Q.lt_or_eq with L|L
    · rw [if_pos L]
      exact ⟨le_self_add,Strict L⟩
    · rw [if_neg L.not_lt]
      have T : (ω:O)^((ackExp a+1)+1)=muVal R a := (nextQ_eq a).symm.trans L
      obtain ⟨r,RA,Rb⟩ := terminal_succ_cap hR AA E T
      have Lo : a*(ackExp a+3)≤terminalCap R a ((ackExp a+1)+1) := by rw [Rb,W]; exact le_self_add
      have H : a*(ackExp a+3)≤lowerChart R a v (lhVal a) := by
        change a*(ackExp a+3)≤lowerChart R a (nuVal R a (nextQ a)) (lhVal a)
        rw [nextQ_eq]
        exact Lo
      have H' := (chart_adjunction hR AA E V.1.2).2 H
      rw [←add_zero (a*(ackExp a+3)),lift_mul_add a1.pos,K,kappaVal_zero hR,add_zero] at H'
      exact ⟨le_self_add,H'⟩
  have LP : p<q := (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono
    ((add_lt_add_iff_left _).2 (by norm_num : (2:O)<3)))
  have D := cube_double_in_bar hR AH E Q (bar_bounds B le_self_add LP.le)
  have Va : a∣v := (congrArg (fun k=>k∣v) K).mp V.2.1
  have RT : R 2 v q := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
    ⟨B,by rw [K]; exact dvd_add Va (dvd_mul_right _ _)⟩
  exact ⟨⟨v,VP,p,LP,D,RT⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2,
    fun I=>(Strict I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem next_native_exact {R : Rows} (hR : presents (·≤2) false R) :
    muVal R nextVertex=nextQ nextVertex ∧ lhVal nextVertex=nextPeak R nextVertex := by
  let a := nextVertex
  have AH := nextVertex_lt
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have E := nextVertex_eps
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Q : nextQ a≤muVal R a := cube_next_admitted hR AH.le
  obtain ⟨P,TL,Strict⟩ := next_peak_witness hR AH.le E Q
  have Reach : R 1 a (lhVal a) := by
    have G := (kappaVal_spec hR AA).2.1.1
    rwa [K] at G
  have No : ¬nextPeak R a<lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_cubePlus hR Reach T P
    obtain ⟨b,BT,H⟩ := cubePlus_forces_next hR (TA.trans AH) X J
    exact (BT.trans TA).not_ge (nextVertex_min H)
  exact ⟨Q.antisymm' (le_of_not_gt fun U=>No (Strict U)),TL.antisymm (le_of_not_gt No) |>.symm⟩

#print axioms cubePlus_forces_next
#print axioms next_native_exact
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalEndpoint
