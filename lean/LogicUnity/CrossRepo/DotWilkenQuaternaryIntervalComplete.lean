import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalWalls
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalOrdinary
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalRepair
import LogicUnity.CrossRepo.DotWilkenTernaryTerminalNative
import LogicUnity.CrossRepo.WilkenIntervalGammaOmega
import LogicUnity.CrossRepo.DotWilkenFinitePlanesWall
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRepaired
import LogicUnity.CrossRepo.DotWilkenLimitDiagonalRaw

/-!
# The local and global repaired totals at the finite diagonals
-/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalComplete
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



open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls




open DotWilkenQuaternaryCubeLocation (high_iff_cube_family all_weak_iff)
open DotWilkenQuaternaryCubeComplete (cube_next_eq)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal)
open DotWilkenQuaternaryCubeFull (cube_agreement_of_residual)
open DotWilkenQuaternaryIntervalPositive (all_positive_forward highest_outer_of_not_cube)
open DotWilkenQuaternaryIntervalWalls (ternary_agreement_iff_residuals)
open DotWilkenQuaternaryIntervalOrdinary (low_coordinates low_positive_iff ordinary_branch_comparison_through_lower_section)
open DotWilkenQuaternaryIntervalEndpoint (nextVertex nextVertex_lt nextVertex_min nextVertex_eps)
open DotWilkenQuaternaryIntervalRepair (next_endpoint_agreement cubePhase_eps)
open DotWilkenNonweakAgreementComplete (nonweak_agreement_of_earlier)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenBridgeMixedBranchArgument (phaseB)
open WilkenInterval (CompleteBelow assemble)
theorem matched_ternary_coordinate_of_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (B : a<nativeChainIndex 1) (H : Diagonal R a) (NotHigh : ¬HighHost R a) :
    ∃ c δ i,0<c ∧ c<a ∧ δ<a ∧ i<a ∧ ternaryPlane c δ i=a := by
  obtain ⟨AH,E,Q⟩ := H
  have H0 : Diagonal R a := ⟨AH,E,Q⟩
  obtain ⟨c,δ,Host⟩ : ∃ c δ,ArbHost c R δ a := by
    rcases below_high_classify hR AH E H0 (lt_of_not_ge fun C=>NotHigh ⟨AH,E,C⟩) with
      ⟨n,δ,D,M⟩|⟨c,δ,Cw,C,D,M⟩
    · have C : (((n+1:ℕ):O))<a := (natCast_lt_omega0 _).trans
        ((le_self_add : ω≤ω+ω).trans_lt (double_omega_below_epsilon E))
      exact ⟨_,δ,(by simp),C,D,AH,E,(finite_outer_mode a δ n).trans_le M.ge⟩
    · exact ⟨c,δ,omega0_pos.trans_le Cw,C,D,AH,E,M.ge⟩
  obtain ⟨CP,CA,D,AH,E,Q⟩ := Host
  have H : ArbHost c R δ a := ⟨CP,CA,D,AH,E,Q⟩
  have F := all_positive_forward hR B.le H
  have T : a∈Set.range (ternaryTower c) := by
    rcases eq_zero_or_pos δ with Z|L
    · change a∈Set.range (veblenWith (ternaryTower c) δ) at F
      rwa [Z,veblenWith_zero] at F
    · exact ⟨a,by simpa only [veblenWith_zero] using (mem_range_veblenWith
        (ternary_tower_normal c) L.ne').1 F 0 L⟩
  obtain ⟨d,CD,DA,Dr,DN⟩ := highest_outer_of_not_cube (fun X=>NotHigh ((high_iff_cube_family hR B.le).2 X)) E CA T
  obtain ⟨m,i,_,MA,IA,X⟩ := highest_inner E (one_lt_of_eps E).pos
    (show a∈Set.range (ternaryPlane d 0) from by
      change a∈Set.range (veblenWith (ternaryTower d) 0); rwa [veblenWith_zero]) DN
  exact ⟨d,m,i,CP.trans_le CD,DA,MA,IA,X⟩


theorem all_lower_arity_wall_step {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a<nativeChainIndex 1) (E : IsEps a)
    (Down : a∉Set.range (deriv cubeFamily)) (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  by_cases High : HighHost R a
  · obtain ⟨i,rfl⟩ := (high_iff_cube_family hR H.le).1 High
    have I : i<cubeFamily i := (cube_family_normal.strictMono.id_le i).lt_of_ne
      (fun J=>Down ((mem_range_deriv cube_family_normal).2 (congrArg cubeFamily J.symm)))
    exact cube_agreement_of_residual hR H I (Earlier _ ((Wilken2021.logend_le_self _).trans_lt I))
  by_cases D : Diagonal R a
  · obtain ⟨c,δ,i,CP,C,d,I,rfl⟩ := matched_ternary_coordinate_of_diagonal hR H D High
    exact (DotWilkenQuaternaryIntervalWalls.ternary_agreement_iff_residuals hR CP H C d I).2
      (congrArg₂ (·+·) (Earlier _ (arbResid_lt E C d)) (Earlier _ ((Wilken2021.logend_le_self _).trans_lt I)))
  by_cases W : WeakCycle R a
  · obtain ⟨δ,d,i,I,rfl,M⟩ := low_coordinates hR H W D
    rcases eq_zero_or_pos δ with rfl|P
    · have Z : phaseB 0 i=G i := by rw [phaseB,veblenWith_zero]
      rw [Z] at H I Earlier ⊢
      obtain ⟨K,Q,N,L,T⟩ := ordinary_branch_comparison_through_lower_section hR H I
      exact ⟨K,Q,N,T.2 (Earlier _ L)⟩
    · exact (low_positive_iff hR d H I P M).2
        (congrArg₂ (·+·) (Earlier _ ((Wilken2021.logend_le_self _).trans_lt d))
          (Earlier _ ((Wilken2021.logend_le_self _).trans_lt I)))
  exact nonweak_agreement_of_earlier hR H E (fun N=>W ((all_weak_iff hR H.le).2 N)) Earlier

theorem complete_below_iff_strict_quaternary {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B≤nativeChainIndex 1) :
    CompleteBelow R B ↔
    ∀ a<B,a∈Set.range (deriv cubeFamily)→(∀ b<a,ExactWall b)→Agreement R a := by
  refine ⟨fun F a H M _=>?_,fun F=>?_⟩
  · obtain ⟨i,rfl⟩ := M
    have E : IsEps (deriv cubeFamily i) := by
      rw [←cube_next_eq]
      exact cubePhase_eps 1 i
    exact (F _ H).2.2 E
  · refine assemble hR BH ?_
    intro a H E Earlier
    by_cases M : a∈Set.range (deriv cubeFamily)
    · exact F a H M Earlier
    · exact all_lower_arity_wall_step hR (H.trans_le BH) E M Earlier

theorem below_first_strict_quaternary {R : Rows} (hR : presents (·≤2) false R) :
    CompleteBelow R nextVertex :=
  (complete_below_iff_strict_quaternary hR nextVertex_lt.le).2
    (fun _ H M _=>(H.not_ge (nextVertex_min M)).elim)

theorem through_first_strict_quaternary {R : Rows} (hR : presents (·≤2) false R) :
    ∀ a≤nextVertex,kappaVal R a=fixedOps.kappa [] a ∧ ExactWall a ∧ (IsEps a→Agreement R a) := by
  intro a H
  rcases H.lt_or_eq with L|rfl
  · exact below_first_strict_quaternary hR a L
  · have X := next_endpoint_agreement hR
    exact ⟨X.1,X.2.2.2,fun _=>X⟩

#print axioms all_lower_arity_wall_step
#print axioms complete_below_iff_strict_quaternary
#print axioms through_first_strict_quaternary
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalComplete
