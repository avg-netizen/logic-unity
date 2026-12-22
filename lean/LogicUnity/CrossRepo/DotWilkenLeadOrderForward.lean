import LogicUnity.CrossRepo.DotWilkenLeadOrderClosed
import LogicUnity.CrossRepo.DotWilkenCubeOuterRankRoom
import LogicUnity.CrossRepo.DotWilkenCubeInnerRankRoom
import LogicUnity.CrossRepo.DotWilkenNonweakPhaseRoom
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderForward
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
open DotWilkenCubeOuterRankRoom
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)

open DotWilkenCubeOuterRoom DotWilkenCubeOuterBadge DotWilkenCubeOuterPacket
open DotWilkenCubeOuterClosed


open DotWilkenLeadingInnerMode DotWilkenLeadingInnerMarker
open DotWilkenLeadOrderClosed DotWilkenLeadOrderRoom
variable {k c : O}
theorem arithmetic_position_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {B δ : O} (T : LeadingMarker k c R δ)
    {f : O→O} (Fn : IsNormal f)
    (Arith : ∀ a ≤ B,LeadingHost k c R δ a→a∈Set.range f) :
    ∀ η : O,∀ {a i : O},a ≤ B → LeadingHost k c R δ a → f i=a → η < a →
    LeadingRoom k c R a δ (kappaVal R (leadingResid k c δ+η)) →
    η=0 ∨ (0 < i ∧ (ω:O)^η∣i) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro a i AB H Ei L W
    obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
    have H : LeadingHost k c R δ a := ⟨K2,KA,CA,D,AH,E,Q⟩
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have E' := principal_of_eps E
    have L0 := leadingResid_lt E KA CA D
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨r,rfl⟩|Lim
    · exact Or.inl rfl
    · have RL := (Order.lt_succ r).trans L
      have A := E' L0 RL
      rw [Order.succ_eq_add_one,←add_assoc] at W
      rw [Order.succ_eq_add_one]
      have G := (leading_wall_index_successor_iff_cofinal hR T H A (le_self_add : leadingResid k c δ ≤ _)).1 W
      have P : 0 < i := by
        obtain ⟨b,_,Ba,Hb,_⟩ := G 0 (one_lt_of_eps E).pos
        obtain ⟨j,J⟩ := Arith b (Ba.le.trans AB) Hb
        exact zero_le.trans_lt (Fn.strictMono.lt_iff_lt.1 (J.trans_lt (Ba.trans_eq Ei.symm)))
      refine Or.inr ⟨P,opow_succ_dvd_of_cofinal ?_⟩
      intro j J
      have JB : f j < a := (Fn.strictMono J).trans_eq Ei
      obtain ⟨b,Zb,Ba,Hb,Rb⟩ := G (max (f j) r) (max_lt JB RL)
      obtain ⟨k,K⟩ := Arith b (Ba.le.trans AB) Hb
      have Rb' := (le_max_right (f j) r).trans_lt Zb
      have R := IH r (Order.lt_succ r) (Ba.le.trans AB) Hb K Rb' Rb
      refine ⟨k,Fn.strictMono.lt_iff_lt.1 ((le_max_left (f j) r).trans_lt (Zb.trans_eq K.symm)),
        Fn.strictMono.lt_iff_lt.1 (K.trans_lt (Ba.trans_eq Ei.symm)),?_⟩
      rcases R with rfl|⟨_,V⟩
      · rw [opow_zero]; exact one_dvd _
      · exact V
    · have X : leadingResid k c δ+η < a := E' L0 L
      have A (r : O) (RL : r < η) : r=0 ∨ (0 < i ∧ (ω:O)^r∣i) := by
        have J := (kappaVal_strictMono hR ((add_lt_add_iff_left _).2 RL) (X.trans AA)).le
        exact IH r RL AB H Ei (RL.trans L) (leading_room_mono W J)
      have P : 0 < i := by
        rcases A 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with Z|⟨P,_⟩
        · exact (one_ne_zero Z).elim
        · exact P
      refine Or.inr ⟨P,opow_dvd_of_forall_lt fun r R=>?_⟩
      rcases A (r+1) (Lim.add_one_lt R) with Z|⟨_,D⟩
      · exact ((lt_add_one r).trans_eq Z).not_ge zero_le |>.elim
      · exact D

theorem leading_arithmetic_forward {R : Rows} (hR : presents (· ≤ 2) false R)
    {B : O} (BA : B < A) {f : O→O} (F : IsNormal f)
    (Base : ∀ a ≤ B,LeadingHost k c R 0 a→a∈Set.range f) :
    ∀ δ a : O,a ≤ B→LeadingHost k c R δ a→a∈Set.range (veblenWith f δ) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    rintro a AB ⟨K2,KA,CA,D,AH,E,Q⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨γ,rfl⟩|L
    · rw [veblenWith_zero]
      exact Base a AB ⟨K2,KA,CA,D,AH,E,Q⟩
    · have J := Order.lt_succ γ
      obtain ⟨M⟩ := all_leading_markers hR ((by norm_num : (0:O) < 2).trans_le K2) (KA.trans_le AB |>.trans BA) (CA.trans_le AB |>.trans BA) (J.trans D |>.trans_le AB |>.trans BA)
      have S := (leading_mode_next_iff hR AH E).1 (by simpa only [←Order.succ_eq_add_one] using Q)
      have H0 : LeadingHost k c R γ a := ⟨K2,KA,CA,J.trans D,AH,E,S.le⟩
      obtain ⟨i,I⟩ := IH γ J a AB H0
      have Fn := isNormal_veblenWith F γ
      have IA : i ≤ a := (Fn.strictMono.id_le i).trans_eq I
      have Eq : i=a := IA.antisymm (le_of_not_gt fun L=>by
        have L1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt L
        have C : leadingResid k c γ+(i+1) < a := (principal_of_eps E)
          (leadingResid_lt E KA CA (J.trans D)) L1
        have R : kappaVal R (leadingResid k c γ+(i+1)) < a :=
          (kappaVal_strictMono hR C (AH.trans_lt (nativeChainIndex_lt_A 1))).trans_eq
            (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E)
        have V := arithmetic_position_bound hR M Fn (fun b B H=>IH γ J b B H)
          (i+1) AB H0 I L1 ((leading_all_room_iff hR H0).1 S _ R)
        obtain ⟨Ip,Div⟩ := V.resolve_left (lt_add_one i).bot_lt.ne'
        exact (lt_add_one i).not_ge
          ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd Ip.ne' Div)))
      rw [Order.succ_eq_add_one]
      exact (veblen_mode_next F γ a).2 (Eq ▸ I)
    · apply (mem_range_veblenWith F L.pos.ne').2
      intro γ J
      have K := L.add_one_lt J
      exact (veblen_mode_next F γ a).1 (IH (γ+1) K a AB
        ⟨K2,KA,CA,K.trans D,AH,E,((leadingMode_strict a k c) K).le.trans Q⟩)



#print axioms arithmetic_position_bound
#print axioms leading_arithmetic_forward
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderForward
