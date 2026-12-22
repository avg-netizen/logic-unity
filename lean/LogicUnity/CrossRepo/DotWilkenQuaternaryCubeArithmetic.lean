import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRead
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower
import LogicUnity.CrossRepo.WilkenIntervalParameters
import LogicUnity.CrossRepo.DotWilkenNonweakAgreementComplete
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

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeArithmetic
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


open FiniteArityVeblen (V V_normal base_fixes)
open DotWilkenQuaternaryCubeGeometry
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak)
open DotWilkenAckermannEndpointRepaired (cube_local)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open private erased_tail_evaluates_globally from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

def cubeFamily (i : O) : O := V (ω^·) [1,0,0] i

theorem cube_family_normal : IsNormal cubeFamily :=
  V_normal (isNormal_opow one_lt_omega0) (by simp) [1,0,0]

theorem cube_family_eps (i : O) : IsEps (cubeFamily i) :=
  base_fixes (isNormal_opow one_lt_omega0) (by simp) one_pos [0,0] i

theorem cube_family_admitted {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i≤nativeChainIndex 1) : CubeHost R (cubeFamily i) := by
  let a := cubeFamily i
  have E := cube_family_eps i
  have C : ∀ c∈([1,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
  have L := native_finite_arity_veblen_lower hR ([1,0]:List O) 0 i (c:=1) (by simp [lastNonzero])
    C (one_lt_of_eps E).pos H
  refine ⟨H,E,?_⟩
  have NL : ¬IsSuccLimit (1:O) := fun Q=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit Q)
  have P : polyAt a [1,0] 0=ackExp a := by
    simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  change (ω:O)^(polyAt a [1,0] (limPart 0)+(if (0:O)<ω ∧ ¬IsSuccLimit (1:O) then 1 else 0)+0%ω)≤muVal R a at L
  rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,P,Ordinal.mod_eq_of_lt omega0_pos,add_zero] at L
  exact L

theorem cube_repaired_parameters {i : O} (H : cubeFamily i<towerID 1) (I : i<cubeFamily i) :
    let a := cubeFamily i
    muBase 1 a=ackQ a ∧ lambdaOp stdΩ (baseΩ a) a=a*ackExp a+logend i := by
  let a := cubeFamily i
  have E := cube_family_eps i
  have C : ∀ c∈([1,0]:List O),c<a := by
    intro c L
    simp only [List.mem_cons,List.not_mem_nil,or_false] at L
    rcases L with rfl|rfl
    · exact one_lt_of_eps E
    · exact (one_lt_of_eps E).pos
  have B : a<oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf H.le
  obtain ⟨⟨c,Cc,M⟩,L⟩ := finite_parameters (d:=(1:O)) one_pos [0] 0 i B C (one_lt_of_eps E).pos I
  have S : c=(1:O) := by simpa [lastNonzero] using Cc.symm
  subst c
  have NL : ¬IsSuccLimit (1:O) := fun Q=>one_lt_omega0.not_ge (omega0_le_of_isSuccLimit Q)
  have P : polyAt a [1,0] 0=ackExp a := by
    simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one]
  refine ⟨?_,?_⟩
  · change muBase 1 a=(ω:O)^(polyAt a [1,0] (limPart 0)+
      ((if (0:O)<ω ∧ ¬IsSuccLimit (1:O) then (1:ℕ) else 0):O)+0%ω) at M
    rw [if_pos ⟨omega0_pos,NL⟩,limPart_eq_zero_of_lt_omega omega0_pos,P,
      Ordinal.mod_eq_of_lt omega0_pos,add_zero] at M
    simpa only [ackQ,Nat.cast_one] using M
  · change lambdaOp stdΩ (baseΩ a) a=polyAt a [1,0,0] 0+logend i at L
    have T : polyAt a [1,0,0] 0=a*ackExp a := by
      simp [polyAt,ackExp,show (2:O)=1+1 by norm_num,
        show (3:O)=1+(1+1) by norm_num,opow_add_one,opow_add,opow_one,mul_assoc]
    rwa [T] at L

theorem cube_local_with_tail {a r : O} (E : IsEps a) (H : a≤towerID 1) (R : r<a) :
    LocalValue a (a*ackExp a+r) (a*(ackExp a+2)+(trackingPair [] r).total) := by
  let p := a*ackExp a
  have AP := (one_lt_of_eps E).pos
  have PP : (ω:O)^(a+(a+a))=p := by
    change (ω:O)^(a+(a+a))=a*ackExp a
    rw [opow_add,opow_add,E,ackExp]
  have L0 : a≤p := by
    have W : a*1≤a*ackExp a := mul_le_mul_right
      (one_le_iff_pos.2 (mul_pos AP AP)) a
    rw [mul_one] at W
    exact W
  refine LocalValue.add_small PP (R.trans_le L0) (cube_local E H) ?_ ?_
  · intro Z
    rw [Z,empty_tracking_zero_total]
  · intro _
    intro s S X
    exact congrArg Pair.total ((erased_tail_evaluates_globally E H s S (X.trans_lt R)).trans (congrArg (trackingPair []) X))

theorem cube_repaired_wall {i : O} (B : cubeFamily i<towerID 1) (I : i<cubeFamily i) :
    let a := cubeFamily i
    muBase 1 a=ackQ a ∧ (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a)+a*(ackExp a+2)+(trackingPair [] (logend i)).total := by
  let a := cubeFamily i
  have E := cube_family_eps i
  obtain ⟨M,L⟩ := cube_repaired_parameters B I
  have Q : 1<muBase 1 a := by
    rw [M,ackQ]
    exact one_lt_opow.2 ⟨one_lt_omega0,(lt_add_one _).bot_lt.ne'⟩
  refine ⟨M,?_⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+_+_
  rw [add_assoc]
  apply wall_of_local E B Q
  intro s S X
  exact cube_local_with_tail E B.le ((Wilken2021.logend_le_self i).trans_lt I) s S (X.trans L)

#print axioms cube_family_admitted
#print axioms cube_repaired_parameters
#print axioms cube_repaired_wall
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeArithmetic
