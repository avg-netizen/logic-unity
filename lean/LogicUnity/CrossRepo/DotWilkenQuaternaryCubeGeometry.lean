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

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeGeometry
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

def CubeHost (R : Rows) (a : O) : Prop :=
  a≤nativeChainIndex 1 ∧ IsEps a ∧ ackQ a≤muVal R a

def CubeRoom (R : Rows) (a r : O) : Prop :=
  r<a ∧ ackPeak R a+r≤lhVal a

theorem cube_terminal_geometry {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (T : muVal R a=ackQ a) :
    ∃ r<a,lhVal a=ackPeak R a+r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have P := ack_cap_previous hR AA E T.ge
  have Q : (ω:O)^(ackExp a+1)=muVal R a := T.symm
  obtain ⟨r,RR,W⟩ := successor_power_terminal_residue hR AA E Q
  have C := powerWidthIdx_mul hR AA E
    (((isNormal_opow one_lt_omega0).strictMono (lt_add_one (ackExp a))).trans_eq Q)
  rw [K] at C
  change a*powerWidthIdx R a (ackExp a)=nuWidth R a ((ω:O)^ackExp a) at C
  rw [←show powerCap R a (ackExp a)=a*powerWidthIdx R a (ackExp a) from rfl,P] at C
  refine ⟨r,RR.trans_eq K,?_⟩
  rw [W,←C,ackPeak,ackQ]

theorem cube_nonterminal_endpoint {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (T : ackQ a<muVal R a) :
    ackPeak R a+a=nuVal R a (ackQ a+1) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have P := ack_cap_previous hR AA E T.le
  have W := (powerCap_succ hR AA E T).trans (congrArg (·+a) P)
  have N : nuWidth R a (ackQ a)=a*(ackExp a+2)+a := by
    rw [ackQ,←powerWidthIdx_mul hR AA E T,K]
    exact W
  have L := nuWidth_endpoint hR AA E T
  rw [N,←add_assoc] at L
  exact L

theorem cube_room_of_strict {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (T : ackQ a<muVal R a) (L : r<a) :
    CubeRoom R a r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have W := cube_nonterminal_endpoint hR AH E T
  have N := nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt T)
  exact ⟨L,(((add_lt_add_iff_left _).2 L).trans_eq W).le.trans N.1.2⟩

theorem cube_room_bar {R : Rows} (hR : presents (·≤2) false R)
    {a r p : O} (H : CubeHost R a) (Room : CubeRoom R a r)
    (L : nuVal R a (ackQ a)≤p) (U : p≤ackPeak R a+r) :
    p∈blockJBar R a (ackQ a) := by
  obtain ⟨AH,E,Q⟩ := H
  unfold blockJBar
  rcases Q.lt_or_eq with F|F
  · rw [if_pos F]
    exact ⟨L,(U.trans_lt ((add_lt_add_iff_left _).2 Room.1)).trans_eq (cube_nonterminal_endpoint hR AH E F)⟩
  · rw [if_neg F.not_lt]
    exact ⟨L,U.trans Room.2⟩

theorem cube_all_room_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : CubeHost R a) :
    ackQ a<muVal R a ↔ ∀ r<a,CubeRoom R a r := by
  obtain ⟨AH,E,Q⟩ := H
  refine ⟨fun T _ L=>cube_room_of_strict hR AH E T L,?_⟩
  intro F
  rcases Q.lt_or_eq with T|T
  · exact T
  obtain ⟨r,R,W⟩ := cube_terminal_geometry hR AH E T.symm
  have R1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt R
  have M := (F (r+1) R1).2.trans_eq W
  exact ((lt_add_one r).not_ge ((add_le_add_iff_left _).1 M)).elim

theorem cube_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : CubeHost R a) : CubeRoom R a 0 := by
  obtain ⟨AH,E,Q⟩ := H
  exact ⟨(one_lt_of_eps E).pos,by rw [add_zero]; exact (DotWilkenAckermannEndpointExact.ack_peak_witness hR AH E Q).2.1⟩

theorem earlier_cube_bar_width {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (M : muVal R a=ackQ a) (P : 0<ξ) (T : ξ<muVal R a) :
    nuWidth R a ξ≤a*(ackExp a+2) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨g,n,L⟩ := exact_last_power P
  have Y : (ω:O)^g≤ξ := by
    rw [L]
    simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 (lt_add_one n).bot_lt) ((ω:O)^g)
  have G := (opow_lt_opow_iff_right one_lt_omega0).1 ((Y.trans_lt T).trans_eq M)
  have D : g≤ackExp a := Order.lt_add_one_iff.1 G
  have E0 : (ω:O)^ackExp a<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_eq M.symm
  have F : powerCap R a g≤powerCap R a (ackExp a) := by
    rcases D.lt_or_eq with D|rfl
    · exact (powerCap_strict hR AA E D E0).le
    · exact le_rfl
  have J := ack_cap_previous hR AA E M.ge
  have W := powerWidthIdx_mul hR AA E (Y.trans_lt T)
  rw [K] at W
  rw [show ξ=(ω:O)^g*n+(ω:O)^g from L.trans (mul_add_one _ _),
      nuWidth_shift hR AA E (opow_pos _ omega0_pos)
        ((L.trans (mul_add_one _ _)).symm ▸ T),←W]
  exact F.trans_eq J

#print axioms cube_terminal_geometry
#print axioms cube_nonterminal_endpoint
#print axioms cube_all_room_iff
#print axioms earlier_cube_bar_width
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeGeometry
