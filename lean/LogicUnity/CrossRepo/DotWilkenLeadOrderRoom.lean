import LogicUnity.CrossRepo.DotWilkenLeadOrderTransfer
import LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer
import LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
import LogicUnity.CrossRepo.DotWilkenCubeOuterPacket
import LogicUnity.CrossRepo.DotWilkenCubeInnerPacket
import LogicUnity.CrossRepo.DotWilkenNonweakPhasePacket
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderRoom
open DotWilkenNonweakPhasePacket DotWilkenNonweakPhaseBaseline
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
open DotWilkenCubeInnerBadge DotWilkenCubeInnerPacket
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)

open DotWilkenCubeOuterRoom DotWilkenCubeOuterBadge DotWilkenCubeOuterPacket
open DotWilkenCubeOuterClosed
open DotWilkenCubeOuterTransfer (q_arb_room_diagram_copy)


open DotWilkenLeadingInnerMode DotWilkenLeadingInnerRoom DotWilkenLeadingInnerMarker
open DotWilkenLeadOrderReflect DotWilkenLeadOrderTransfer
variable {k c : O}
theorem leading_room_mono {R : Rows} {a δ r s : O} (H : LeadingRoom k c R a δ s) (L : r ≤ s) :
    LeadingRoom k c R a δ r :=
  ⟨L.trans_lt H.1,((add_le_add_iff_left _).2 L).trans H.2⟩

theorem leading_room_at_kappa_iff_wall {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ x : O} (Base : LeadingHost k c R δ a) (X : x < a) :
    LeadingRoom k c R a δ (kappaVal R x) ↔ LeadingRoom k c R a δ (lhVal x) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := Base
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Xr := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have KP := kappaVal_le_lhVal hR (X.trans AA)
  refine ⟨?_,fun W=>leading_room_mono W KP⟩
  intro M
  rcases eq_zero_or_pos x with rfl|X0
  · simpa only [lhVal_zero,kappaVal_zero hR] using M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let p := leadingCrest k c R a δ
  let v := nuVal R a (leadingMode a k c δ)
  have DV : kappaVal R a∣v := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Pd : a∣p := dvd_add (show a∣v from K ▸ DV)
    (dvd_mul_right a (leadingGridExp a k c δ))
  obtain ⟨j,J⟩ := Pd
  have PR : R 1 (p+kappaVal R x) (p+lhVal x) := by
    rw [J,←show kappaVal R a*j=a*j from congrArg (·*j) K]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (X0.trans_le (le_kappaVal hR (X.trans AA))) KP (Xr.le.trans_eq K.symm)).1.2
      (kappaVal_spec hR (X.trans AA)).2.1.1
  have Root := (kappaVal_spec hR AA).2.1.1
  have LB : kappaVal R a ≤ p+kappaVal R x := (nuVal_mem_nuSet hR a1 AA ai Q).1.1.trans
    (le_self_add.trans le_self_add)
  exact ⟨Xr,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans ((laws hR).between Root LB M.2) PR)⟩

theorem leading_room_successor_of_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ r : O} (H : LeadingHost k c R δ a) (S : LeadingRoom k c R a δ r)
    (D : ∀ z < a,∃ b,z < b ∧ b < a ∧ LeadingHost k c R δ b ∧ LeadingRoom k c R b δ r) :
    LeadingRoom k c R a δ (r+1) := by
  obtain ⟨K2,KA,CA,DA,AH,E,Q⟩ := H
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have lim := NativeMuFirstLevel.eps_limit E a1.pos
  refine ⟨lim.add_one_lt S.1,?_⟩
  let top := leadingCrest k c R a δ+r
  have C : top+1 < Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (S.2.trans_lt (lhVal_lt_coreBound AA))
  have base := (nuVal_mem_nuSet hR a1 AA ai Q).1.1
  rw [K] at base
  have L : a ≤ top+1 := base.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have F := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR AA E K L C
    (fun Y Yb=>by
      have B (x : O) (X : x∈Y) : a ≤ x ∧ x ≤ leadingCrest k c R a δ+r :=
        ⟨(Yb x X).1,Order.lt_add_one_iff.1 (Yb x X).2⟩
      obtain ⟨b,Ba,f,FI,FO⟩ := leading_room_diagram_copy hR ⟨K2,KA,CA,DA,AH,E,Q⟩ S D Y B
      have lt := (lhVal_lt_kappaVal_of_lt hR Ba AA).trans_eq K
      exact ⟨f,⟨FI.1,fun x hx y hy J=>(FI.2.1 x hx y hy).1 J,
        fun x hx y hy J=>(FI.2.2 x hx y hy).1 J⟩,fun x X=>(FO x X).2.trans_lt lt⟩)
  have t : R 1 (kappaVal R a) (top+1) := by rwa [K]
  rw [←add_assoc]
  exact (kappaVal_spec hR AA).2.1.2 t

theorem leading_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ x : O} (T : LeadingMarker k c R δ) (M : LeadingHost k c R δ a) (X : x < a) (Base : leadingResid k c δ ≤ x) :
    LeadingRoom k c R a δ (kappaVal R (x+1)) ↔
      ∀ z < a,∃ b,z < b ∧ b < a ∧ LeadingHost k c R δ b ∧ LeadingRoom k c R b δ (kappaVal R x) := by
  have AA := M.2.2.2.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit M.2.2.2.2.2.1 (one_lt_of_eps M.2.2.2.2.2.1).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR M.2.2.2.2.1 M.2.2.2.2.2.1
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (leadingResid k c δ) ≤ lhVal x := by
    rcases Base.lt_or_eq with F|F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro R z Z
    obtain ⟨b,Bz,Ba,B,WR⟩ := leading_room_successor_reflects hR T M (lhVal_mem XX) FL R z Z
    exact ⟨b,Bz,Ba,B,leading_room_mono WR (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z < a) (sr : s ≤ lhVal x) :
        ∃ b,z < b ∧ b < a ∧ LeadingHost k c R δ b ∧ LeadingRoom k c R b δ s := by
      obtain ⟨b,Z,B,H,T⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T.1
      exact ⟨b,Z,B,H,leading_room_mono ((leading_room_at_kappa_iff_wall hR H XB).1 T) sr⟩
    have Lower (s : O) : s ≤ lhVal x → LeadingRoom k c R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨j,rfl⟩|Lim
        · exact leading_room_mono (leading_baseline hR M) zero_le
        · have U : j ≤ lhVal x := (Order.lt_succ j).le.trans sr
          simpa only [Order.succ_eq_add_one] using leading_room_successor_of_cofinal hR M
            (IH j (Order.lt_succ j) U) (fun z Z=>donors z j Z U)
        · refine ⟨sr.trans_lt LX,?_⟩
          rw [(isNormal_add_right (leadingCrest k c R a δ)).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
    exact leading_room_successor_of_cofinal hR M (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)




theorem leading_all_room_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a δ : O} (H : LeadingHost k c R δ a) :
    leadingMode a k c δ < muVal R a ↔ ∀ r < a,LeadingRoom k c R a δ r := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  refine ⟨fun J _ L=>leading_higher_all_room hR AH E ((by norm_num : (0:O) < 2).trans_le K2) KA CA D J L,?_⟩
  intro W
  rcases Q.lt_or_eq with T|T
  · exact T
  have Limit := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Hi := leading_wall_before_next_cell hR AH E ((by norm_num : (0:O) < 2).trans_le K2) KA CA D T.symm
  rw [(isNormal_add_right (leadingCrest k c R a δ)).apply_of_isSuccLimit Limit] at Hi
  exact ((Ordinal.iSup_le fun j : Set.Iio a=>(W j.1 j.2).2).not_gt Hi).elim

#print axioms leading_wall_index_successor_iff_cofinal
#print axioms leading_all_room_iff
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderRoom
