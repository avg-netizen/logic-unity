import LogicUnity.CrossRepo.DotWilkenLeadOrderLocation
import LogicUnity.CrossRepo.DotWilkenCubeOuterForward
import LogicUnity.CrossRepo.DotWilkenCubeInnerForward
import LogicUnity.CrossRepo.DotWilkenNonweakPhaseForward
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenQuartExactNative
open DotWilkenNonweakPhaseForward hiding arithmetic_position_bound
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenNonweakPhaseRoom
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open DotWilkenNonweakPhasePacket
open RnCarlsonRecurrence (smallInterval_recurrence)
open DotWilkenNonweakPhaseNormalize
open DotWilkenNonweakPhaseBadge
open DotWilkenNonweakPhaseGrid DotWilkenBridgeWideTailGeometry
open DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMarkedNativeCut (native_marked_carry_at_restart)
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgePolyPhase hiding phase
open DotWilkenBridgePolyRooms hiding crest Room
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeDisjointPacketExact
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePolyPhase (phase)
open RnKappaIndex RelativeKappaWallRecurrence
open DotWilkenBridgePolyDerivative
open DotWilkenBridgeFiniteGuardReflection
open DotWilkenAckermannFirstLocation DotWilkenAckermannEndpointRepaired
open DotWilkenTernaryTerminalComplete DotWilkenAckermannFirstComplete
open DotWilkenOrdinaryWeak (lowBlock)
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeNextCycleFull
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFiniteBranchWallsTracking
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeSecondTowerTheta (Ω)
open HeightThetaSvo hiding O
open Wilken2021W22Witness hiding A
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 5500000

open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)


open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open private first_coeff_mul_add_base from LogicUnity.CrossRepo.DotWilkenHeightCyclePower

open DotAnswerCoreWall (A rel1 admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenHeight (relative_cycle_wall_mul_nat relative_grid_restart_lh relative_cell_classifier)


open Ordinal Order OriginalProblems.Patterns
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open Alexander313.Carlson (coreBound)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le rows2_rows1)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeFiniteCycleIteration (first_limit_ordinary_no_extras)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4 exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (positive_residual_cannot_leave_cell grid_root_pure_limit_tail_gate)
open DotWilkenBridgePacketDescent (LocalIso subtract_min_root_local_iso)
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open Wilken2021 (IsEps one_lt_of_eps)
open DotWilkenBridgeLimitRoofNormalize (subtract_nongrid_full_local_iso)
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt weak_bare_row)

open DotWilkenLimitInnerBadge
open DotWilkenLimitInnerFan DotWilkenLimitInnerMark DotWilkenLimitInnerPoint
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenLimitInnerPrefix DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerGrid DotWilkenThirdDiagonalInfinity
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open DotAnswerCoreWall (O A)
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartOrder





open DotWilkenCubeInnerGeometry DotWilkenCubeInnerRead DotWilkenCubeInnerRooms
open DotWilkenCubeOuterRankRoom DotWilkenCubeOuterForward
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)

open DotWilkenCubeOuterRoom DotWilkenCubeOuterBadge DotWilkenCubeOuterPacket
open DotWilkenCubeOuterClosed


open DotWilkenLeadingInnerMode DotWilkenLeadingInnerMarker
open DotWilkenLeadOrderRoom DotWilkenLeadOrderForward
variable {k c : O}
theorem arithmetic_position_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {B δ : O} (T : LeadingMarker k c R δ)
    {f : O→O} (Fn : IsNormal f)
    (Arith : ∀ i,δ < f i→f i ≤ B→LeadingHost k c R δ (f i)) :
    ∀ η i : O,δ < f i→f i ≤ B→η < f i→
    (η=0 ∨ (0 < i ∧ (ω:O)^η∣i))→
    LeadingRoom k c R (f i) δ (kappaVal R (leadingResid k c δ+η)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro i D B0 H W
    let a := f i
    have A := Arith i D B0
    obtain ⟨K2,KA,CA,Da,AH,E,Q⟩ := A
    have A : LeadingHost k c R δ a := ⟨K2,KA,CA,Da,AH,E,Q⟩
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have DA := leadingResid_lt E KA CA D
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simpa only [add_zero] using leading_room_mono (T.baseline A) (kappaVal_le_lhVal hR (DA.trans AA))
    · have L : γ < a := (Order.lt_succ γ).trans H
      have L' := (principal_of_eps E) DA L
      obtain ⟨Ip,Div⟩ := W.resolve_left (Order.lt_succ γ).bot_lt.ne'
      rw [Order.succ_eq_add_one,opow_add_one] at Div
      obtain ⟨Il,C⟩ := multiples_cofinal (opow_pos γ omega0_pos) Ip Div
      rw [Order.succ_eq_add_one,←add_assoc]
      apply (leading_wall_index_successor_iff_cofinal hR T A L' le_self_add).2
      intro z Z
      have B : max z (max δ γ) < a := max_lt Z (max_lt D L)
      obtain ⟨j,J,Bj⟩ := (Fn.lt_iff_exists_lt Il).1 B
      obtain ⟨k,kJ,kI⟩ := C j J
      let p := (ω:O)^γ*k
      have X : max z (max δ γ) < f p := Bj.trans (Fn.strictMono kJ)
      have P := (Fn.strictMono kI : f p < a)
      have DP := (le_max_left δ γ).trans_lt ((le_max_right z _).trans_lt X)
      have GP := (le_max_right δ γ).trans_lt ((le_max_right z _).trans_lt X)
      exact ⟨f p,(le_max_left z _).trans_lt X,P,Arith p DP (P.le.trans B0),
        IH γ (Order.lt_succ γ) p DP (P.le.trans B0) GP
          (.inr ⟨zero_le.trans_lt kJ,dvd_mul_right _ _⟩)⟩
    · have X := (principal_of_eps E) DA H
      obtain ⟨P0,Div⟩ := W.resolve_left Lim.pos.ne'
      refine ⟨(kappaVal_strictMono hR X AA).trans_eq K,?_⟩
      have XL := isSuccLimit_add (leadingResid k c δ) Lim
      haveI : Nonempty (Set.Iio (leadingResid k c δ+η)) := ⟨⟨0,XL.pos⟩⟩
      rw [kappaVal_limit hR XL (X.trans AA),
          (isNormal_add_right (leadingCrest k c R a δ)).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro v
      have U : v.1 < ⨆ u : Set.Iio η,leadingResid k c δ+u.1 :=
        v.2.trans_eq ((isNormal_add_right (leadingResid k c δ)).apply_of_isSuccLimit Lim)
      obtain ⟨u,V⟩ := Ordinal.lt_iSup_iff.1 U
      have WR := IH u.1 u.2 i D B0 (u.2.trans H)
        (.inr ⟨P0,(opow_dvd_opow ω u.2.le).trans Div⟩)
      exact (((add_le_add_iff_left _).2 (kappaVal_strictMono hR V
        (((add_lt_add_iff_left _).2 u.2).trans (X.trans AA))).le)).trans WR.2

theorem exact_leading_phase_at_proper_index {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ i : O} (T : LeadingMarker k c R δ)
    {f : O→O} (Fn : IsNormal f) (Ei : f i=a) (I : i < a) (H : LeadingHost k c R δ a)
    (Forward : ∀ b < a,LeadingHost k c R δ b→b∈Set.range f)
    (Backward : ∀ i,δ < f i→f i ≤ a→LeadingHost k c R δ (f i)) :
    muVal R a=leadingMode a k c δ ∧ lhVal a=leadingCrest k c R a δ+lhVal (leadingResid k c δ)+lhVal (logend i) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have H : LeadingHost k c R δ a := ⟨K2,KA,CA,D,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Arith (b : O) (BA : b ≤ a) (U : LeadingHost k c R δ b) : b∈Set.range f := by
    rcases BA.lt_or_eq with L|rfl
    · exact Forward b L U
    · exact ⟨i,Ei⟩
  have Read {η : O} (Y : η < a)
      (W : LeadingRoom k c R a δ (kappaVal R (leadingResid k c δ+η))) :
      η=0 ∨ (0 < i ∧ (ω:O)^η∣i) :=
    DotWilkenLeadOrderForward.arithmetic_position_bound hR T Fn Arith η le_rfl H Ei Y W
  have DP := leadingResid_lt E KA CA D
  have X1 := Lim.add_one_lt I
  have A1 := (principal_of_eps E) DP X1
  have M : muVal R a=leadingMode a k c δ := Q.antisymm' (le_of_not_gt fun O=>by
    have Z := (kappaVal_strictMono hR A1 AA).trans_eq K
    obtain ⟨P,D⟩ := (Read X1 ((leading_all_room_iff hR H).1 O _ Z)).resolve_left
      (lt_add_one i).bot_lt.ne'
    exact (lt_add_one i).not_ge ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd P.ne' D)))
  let d := logend i
  let x := leadingResid k c δ+d
  have DA : d < a := (Wilken2021.logend_le_self i).trans_lt I
  have XA : x < a := (principal_of_eps E) DP DA
  have D1 := Lim.add_one_lt DA
  have Y1 := (principal_of_eps E) DP D1
  have Lower : LeadingRoom k c R a δ (kappaVal R x) := by
    rw [←Ei]
    apply arithmetic_position_lower hR T Fn Backward d i (D.trans_eq Ei.symm) Ei.le (DA.trans_eq Ei.symm)
    rcases eq_zero_or_pos i with Z|P
    · exact Or.inl (by rw [show d=logend i from rfl,Z]; simp [logend])
    · exact Or.inr ⟨P,(positive_last_exponent_divisibility P).2 le_rfl⟩
  have Lo := (leading_room_at_kappa_iff_wall hR H XA).1 Lower
  have Hi : lhVal a ≤ leadingCrest k c R a δ+lhVal x := by
    by_contra! U
    have Z : kappaVal R (leadingResid k c δ+(d+1))=lhVal x+1 := by
      rw [←add_assoc,kappaVal_succ hR (by rw [add_assoc]; exact Y1.trans AA)]
    have Ra : LeadingRoom k c R a δ (kappaVal R (leadingResid k c δ+(d+1))) := by
      refine ⟨(kappaVal_strictMono hR Y1 AA).trans_eq K,?_⟩
      rw [Z,←add_assoc]
      exact add_one_le_of_lt U
    obtain ⟨P,Dv⟩ := (Read D1 Ra).resolve_left (lt_add_one d).bot_lt.ne'
    exact (lt_add_one d).not_ge ((positive_last_exponent_divisibility P).1 Dv)
  have W0 := Hi.antisymm Lo.2
  change lhVal a=leadingCrest k c R a δ+lhVal (leadingResid k c δ+d) at W0
  rw [lhVal_add (DP.trans AA) (DA.trans AA),←add_assoc] at W0
  exact ⟨M,W0⟩



#print axioms arithmetic_position_lower
#print axioms exact_leading_phase_at_proper_index
end
end LogicUnity.CrossRepo.DotWilkenQuartExactNative
