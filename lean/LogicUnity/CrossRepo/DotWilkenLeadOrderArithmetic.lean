import LogicUnity.CrossRepo.DotWilkenLeadOrderForward
import LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalEndpoint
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

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderArithmetic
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


open DotWilkenQuaternaryIntervalEndpoint (nextVertex nextVertex_eq nextVertex_lt nextVertex_eps nextQ nextPeak next_native_exact)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_eps)
open RnTernaryVeblen (F F_normal F_pos)
open DotWilkenTernaryTerminalSquare (local_squares_all)
open DotWilkenThirdDiagonalRoom (modeExp_pos)


open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterCaps DotWilkenCubeOuterClosed
open DotWilkenCubeOuterCell (qArbResid_zero)
open DotWilkenCubeOuterSuffix (qArbResid_infinite)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal cube_family_eps)
open FiniteArityVeblen (Sec sec_props sec_zero V_zeros)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointRepaired (cube_local)
open DotWilkenTernaryTerminalSquare (local_squares_all)


open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry DotWilkenLeadOrderClosed
open DotWilkenCubeOuterArithmetic (qLogend_zero_iff cubeFamily_eq_sec qOuterTower qOuterPlane)

def quartBase (k : O) : O→O := Sec 2 F k
def quartOuter (k c : O) : O→O := Sec 1 (quartBase k) c
def quartPhase (k c δ i : O) : O := V F [k,c,δ] i

theorem quart_base_normal (k : O) : IsNormal (quartBase k) := (sec_props 2 F_normal F_pos k).1
theorem quart_base_pos (k : O) : 0 < quartBase k 0 := (sec_props 2 F_normal F_pos k).2.1
theorem quart_outer_normal (k c : O) : IsNormal (quartOuter k c) :=
  (sec_props 1 (quart_base_normal k) (quart_base_pos k) c).1
theorem quart_outer_pos (k c : O) : 0 < quartOuter k c 0 :=
  (sec_props 1 (quart_base_normal k) (quart_base_pos k) c).2.1

theorem quart_phase_fun (k c δ : O) : quartPhase k c δ=veblenWith (quartOuter k c) δ := rfl
theorem quart_phase_normal (k c δ : O) : IsNormal (quartPhase k c δ) :=
  isNormal_veblenWith (quart_outer_normal k c) δ
theorem quart_phase_eps {k : O} (KP : 0 < k) (c δ i : O) : IsEps (quartPhase k c δ i) :=
  base_fixes F_normal F_pos KP [c,δ] i

theorem quart_base_one : quartBase 1=cubeFamily := cubeFamily_eq_sec.symm
theorem quart_outer_one (c : O) : quartOuter 1 c=qOuterTower c := by rw [quartOuter,quart_base_one]; rfl
theorem quart_phase_one (c δ : O) : quartPhase 1 c δ=qOuterPlane c δ := rfl

theorem quart_outer_zero (k : O) : quartOuter k 0=quartBase k :=
  sec_zero 1 (quart_base_normal k) (quart_base_pos k)

theorem quart_outer_succ (k c : O) :
    quartOuter k (c+1)=deriv (fun δ=>veblenWith (quartOuter k c) δ 0) :=
  RnSmallVeblenOrdinal.sec_succ_eq 0 (quart_base_normal k) (quart_base_pos k) c

theorem quart_base_succ (k : O) :
    quartBase (k+1)=deriv (fun c=>quartOuter k c 0) :=
  RnSmallVeblenOrdinal.sec_succ_eq 1 F_normal F_pos k

theorem quart_last_nonzero {k c : O} (KP : 0 < k) :
    lastNonzero [k,c]=some (if c=0 then k else c) := by
  rcases eq_zero_or_pos c with rfl|CP
  · simp [lastNonzero,KP.ne']
  · simp [lastNonzero,CP.ne']

theorem quart_poly (a k c x : O) : polyAt a [k,c] x=mixExp a k c+x := by
  simp [polyAt,mixExp,headExp,ackExp,show (2:O)=1+1 by norm_num,opow_add_one,opow_one,add_assoc]

theorem quart_exp_formula (a k c δ : O) (KP : 0 < k) :
    let d := if c=0 then k else c
    polyAt a [k,c] (limPart δ)+(if δ < ω ∧ ¬IsSuccLimit d then 1 else 0)+δ%ω=leadingModeExp a k c δ := by
  let d := if c=0 then k else c
  have DP : 0 < d := by
    unfold d
    split
    · exact KP
    · exact pos_of_ne_zero ‹c≠0›
  have J : innerLog k c=logend d := rfl
  change polyAt a [k,c] (limPart δ)+(if δ < ω ∧ ¬IsSuccLimit d then 1 else 0)+δ%ω=_
  rw [quart_poly,leadingModeExp,innerAdm,J]
  by_cases Z : logend d=0
  · rw [if_pos Z]
    rcases lt_or_ge δ ω with D|D
    · rw [if_pos ⟨D,(qLogend_zero_iff DP).1 Z⟩,limPart_eq_zero_of_lt_omega D,add_zero,Ordinal.mod_eq_of_lt D,add_assoc]
    · rw [if_neg (fun H=>D.not_gt H.1),add_zero,add_assoc,limPart_add_mod,
        one_add_eq_modeExp,modeExp,if_neg D.not_gt]
  · rw [if_neg Z,if_neg (fun H=>Z ((qLogend_zero_iff DP).2 H.2)),add_zero,add_assoc,limPart_add_mod]

theorem quart_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ i : O} (K2 : (2:O) ≤ k) (H : quartPhase k c δ i ≤ nativeChainIndex 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i) (D : δ < quartPhase k c δ i) :
    LeadingHost k c R δ (quartPhase k c δ i) := by
  let a := quartPhase k c δ i
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  have E := quart_phase_eps KP c δ i
  have B : ∀ z∈([k,c]:List O),z < a := by
    intro z Z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at Z
    rcases Z with rfl|rfl
    · exact K
    · exact C
  have L := WilkenBridgeFiniteArityNativeLower.native_finite_arity_veblen_lower hR
    ([k,c]:List O) δ i (c:=if c=0 then k else c) (quart_last_nonzero KP) B D H
  change (ω:O)^(polyAt a [k,c] (limPart δ)+(if δ < ω∧¬IsSuccLimit (if c=0 then k else c) then 1 else 0)+δ%ω) ≤ muVal R a at L
  rw [quart_exp_formula a k c δ KP] at L
  exact ⟨K2,K,C,D,H,E,L⟩

#print axioms quart_admitted
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderArithmetic
