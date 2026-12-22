import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeComplete
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubePacket
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeArithmetic
import LogicUnity.CrossRepo.DotWilkenBinaryPhaseTransfer
import LogicUnity.CrossRepo.DotWilkenBinaryPhasePacket
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeFull
open DotWilkenBinaryPhasePacket DotWilkenBinaryPhaseBaseline
open RnCarlsonRecurrence (smallInterval_recurrence)
open DotWilkenNonweakPhaseNormalize
open DotWilkenBinaryPhaseBadge
open DotWilkenBinaryPhaseGrid DotWilkenBridgeWideTailGeometry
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



open DotWilkenQuaternaryCubeGeometry DotWilkenQuaternaryCubePacket DotWilkenQuaternaryCubeArithmetic
open DotWilkenAckermannFirstLocation (HighHost)
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak ackQ_eq)


open DotWilkenQuaternaryCubeRank DotWilkenQuaternaryCubeComplete DotWilkenQuaternaryCubeTransfer
open WilkenLocation (Agreement ExactWall grid_of_cap)
open DotWilkenNonweakAgreementComplete (through_ackermann)
open DotWilkenAckermannFirstLocation (ackVertex)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower

theorem cube_room_successor_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (H : CubeHost R a) (S : CubeRoom R a r)
    (D : ∀ z<a,∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b r) :
    CubeRoom R a (r+1) := by
  obtain ⟨AH,E,Q⟩ := H
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have lim := NativeMuFirstLevel.eps_limit E a1.pos
  refine ⟨lim.add_one_lt S.1,?_⟩
  let c := ackPeak R a+r
  have C : c+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (S.2.trans_lt (lhVal_lt_coreBound AA))
  have base := (nuVal_mem_nuSet hR a1 AA ai Q).1.1
  rw [K] at base
  have L : a≤c+1 := base.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have F := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR AA E K L C
    (fun Y Yb=>by
      have B (x : O) (X : x∈Y) : a≤x ∧ x≤ackPeak R a+r :=
        ⟨(Yb x X).1,Order.lt_add_one_iff.1 (Yb x X).2⟩
      obtain ⟨b,Ba,f,FI,FO⟩ := cube_room_diagram_copy hR ⟨AH,E,Q⟩ S D Y B
      have lt := (lhVal_lt_kappaVal_of_lt hR Ba AA).trans_eq K
      exact ⟨f,⟨FI.1,fun x hx y hy J=>(FI.2.1 x hx y hy).1 J,
        fun x hx y hy J=>(FI.2.2 x hx y hy).1 J⟩,fun x X=>(FO x X).2.trans_lt lt⟩)
  have t : R 1 (kappaVal R a) (c+1) := by rwa [K]
  rw [←add_assoc]
  exact (kappaVal_spec hR AA).2.1.2 t

theorem cube_wall_successor_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (H : CubeHost R a) (X : x<a)
    (C : ∀ z<a,∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b (kappaVal R x)) :
    CubeRoom R a (kappaVal R (x+1)) := by
  have AA := H.1.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit H.2.1 (one_lt_of_eps H.2.1).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.1 H.2.1
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have donors (z s : O) (za : z<a) (sr : s≤lhVal x) :
      ∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b s := by
    obtain ⟨b,Z,B,J,T⟩ := C z za
    have XB := (le_kappaVal hR XX).trans_lt T.1
    exact ⟨b,Z,B,J,cube_room_mono ((cube_room_at_kappa_iff_wall hR J XB).1 T) sr⟩
  have Lower (s : O) : s≤lhVal x → CubeRoom R a s := by
    induction s using Ordinal.lt_wf.induction with
    | h s IH =>
      intro sr
      rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨c,rfl⟩|Lim
      · exact cube_baseline hR H
      · have U : c≤lhVal x := (Order.lt_succ c).le.trans sr
        simpa only [Order.succ_eq_add_one] using cube_room_successor_of_cofinal hR H
          (IH c (Order.lt_succ c) U) (fun z Z=>donors z c Z U)
      · refine ⟨sr.trans_lt LX,?_⟩
        rw [(isNormal_add_right (ackPeak R a)).apply_of_isSuccLimit Lim]
        exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
  exact cube_room_successor_of_cofinal hR H (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)

theorem cube_position_lower {R : Rows} (hR : presents (·≤2) false R) :
    ∀ η i : O,cubeFamily i≤nativeChainIndex 1→η<cubeFamily i→
      (η=0 ∨ (0 < i ∧ (ω:O)^η∣i))→CubeRoom R (cubeFamily i) (kappaVal R η) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro i AHi H W
    let a := cubeFamily i
    have N := cube_family_normal
    have F := cube_family_admitted hR AHi
    have AA := AHi.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AHi F.2.1
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simpa only [kappaVal_zero hR] using cube_baseline hR F
    · have L : γ<a := (Order.lt_succ γ).trans H
      obtain ⟨Ip,Div⟩ := W.resolve_left (Order.lt_succ γ).bot_lt.ne'
      rw [Order.succ_eq_add_one,opow_add_one] at Div
      obtain ⟨Il,C⟩ := multiples_cofinal (opow_pos γ omega0_pos) Ip Div
      rw [Order.succ_eq_add_one]
      apply cube_wall_successor_of_cofinal hR F L
      intro z Z
      have B : max z γ<a := max_lt Z L
      obtain ⟨j,J,Bj⟩ := (N.lt_iff_exists_lt Il).1 B
      obtain ⟨k,kJ,kI⟩ := C j J
      let p := (ω:O)^γ*k
      have X : max z γ<cubeFamily p := Bj.trans (N.strictMono kJ)
      have P := (N.strictMono kI : cubeFamily p<a)
      have SP := P.le.trans AHi
      exact ⟨cubeFamily p,(le_max_left z _).trans_lt X,P,cube_family_admitted hR SP,
        IH γ (Order.lt_succ γ) p SP ((le_max_right z _).trans_lt X)
          (.inr ⟨zero_le.trans_lt kJ,dvd_mul_right _ _⟩)⟩
    · obtain ⟨Ip,Div⟩ := W.resolve_left Lim.pos.ne'
      refine ⟨(kappaVal_strictMono hR H AA).trans_eq K,?_⟩
      haveI : Nonempty (Set.Iio η) := ⟨⟨0,Lim.pos⟩⟩
      rw [kappaVal_limit hR Lim (H.trans AA),
          (isNormal_add_right (ackPeak R a)).map_iSup Ordinal.bddAbove_of_small]
      exact Ordinal.iSup_le fun p=>(IH p.1 p.2 i AHi (p.2.trans H)
        (.inr ⟨Ip,(opow_dvd_opow ω p.2.le).trans Div⟩)).2

theorem cube_native_exact {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i≤nativeChainIndex 1) (I : i<cubeFamily i) :
    let a := cubeFamily i
    muVal R a=ackQ a ∧ lhVal a=ackPeak R a+lhVal (logend i) := by
  obtain ⟨Q,U⟩ := cube_native_upper hR H I
  have D := (Wilken2021.logend_le_self i).trans_lt I
  have W : logend i=0 ∨ (0 < i ∧ (ω:O)^logend i∣i) := by
    rcases eq_zero_or_pos i with rfl|P
    · left
      simp [logend]
    · exact Or.inr ⟨P,(positive_last_exponent_divisibility P).2 le_rfl⟩
  have M := (cube_room_at_kappa_iff_wall hR (cube_family_admitted hR H) D).1
    (cube_position_lower hR (logend i) i H D W)
  exact ⟨Q,U.antisymm M.2⟩

theorem cube_agreement_of_residual {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i<nativeChainIndex 1) (I : i<cubeFamily i)
    (W : ExactWall (logend i)) : Agreement R (cubeFamily i) := by
  let a := cubeFamily i
  obtain ⟨Q,N⟩ := cube_native_exact hR H.le I
  obtain ⟨M,T⟩ := cube_repaired_wall (H.trans_eq HeightChainUpper.host) I
  have G := grid_of_cap hR H (cube_family_eps i) (Q.trans M.symm)
  have V := G.2.2 (ackQ a) Q.ge
  refine ⟨G.1,G.2.1,G.2.2,?_⟩
  unfold ExactWall at W
  rw [N,T,ackPeak,V,M,W]

theorem cube_wall_iff_residual {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i<nativeChainIndex 1) (I : i<cubeFamily i) :
    ExactWall (cubeFamily i) ↔ ExactWall (logend i) := by
  let a := cubeFamily i
  obtain ⟨Q,N⟩ := cube_native_exact hR H.le I
  obtain ⟨M,T⟩ := cube_repaired_wall (H.trans_eq HeightChainUpper.host) I
  have G := grid_of_cap hR H (cube_family_eps i) (Q.trans M.symm)
  have V := G.2.2 (ackQ a) Q.ge
  unfold ExactWall
  rw [N,T,ackPeak,V,M]
  exact ⟨add_left_cancel,congrArg (_+·)⟩

theorem cube_agreement_of_small_residual {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i<nativeChainIndex 1) (I : i<cubeFamily i) (W : logend i≤ackVertex) :
    Agreement R (cubeFamily i) :=
  cube_agreement_of_residual hR H I (through_ackermann hR _ W).2.1

#print axioms cube_room_successor_of_cofinal
#print axioms cube_position_lower
#print axioms cube_native_exact
#print axioms cube_agreement_of_residual
#print axioms cube_wall_iff_residual
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeFull
