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

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRank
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

theorem cube_room_mono {R : Rows} {a r s : O} (H : CubeRoom R a s) (L : r≤s) :
    CubeRoom R a r :=
  ⟨L.trans_lt H.1,((add_le_add_iff_left _).2 L).trans H.2⟩

theorem cubeHost_high {R : Rows} {a : O} (H : CubeHost R a) : HighHost R a := by
  obtain ⟨AH,E,Q⟩ := H
  exact ⟨AH,E,(Ordinal.le_mul_left _ omega0_pos).trans
    ((ackQ_eq E).symm.trans_le Q)⟩
theorem cube_room_at_kappa_iff_wall {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (Base : CubeHost R a) (X : x<a) :
    CubeRoom R a (kappaVal R x) ↔ CubeRoom R a (lhVal x) := by
  obtain ⟨AH,E,Q⟩ := Base
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Xr := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have KP := kappaVal_le_lhVal hR (X.trans AA)
  refine ⟨?_,fun W=>cube_room_mono W KP⟩
  intro M
  rcases eq_zero_or_pos x with rfl|X0
  · simpa only [lhVal_zero,kappaVal_zero hR] using M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let p := ackPeak R a
  let v := nuVal R a (ackQ a)
  have DV : kappaVal R a∣v := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Pd : a∣p := dvd_add (show a∣v from K ▸ DV)
    (dvd_mul_right a ((ackExp a+2)))
  obtain ⟨j,J⟩ := Pd
  have PR : R 1 (p+kappaVal R x) (p+lhVal x) := by
    rw [J,←show kappaVal R a*j=a*j from congrArg (·*j) K]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (X0.trans_le (le_kappaVal hR (X.trans AA))) KP (Xr.le.trans_eq K.symm)).1.2
      (kappaVal_spec hR (X.trans AA)).2.1.1
  have Root := (kappaVal_spec hR AA).2.1.1
  have LB : kappaVal R a≤p+kappaVal R x := (nuVal_mem_nuSet hR a1 AA ai Q).1.1.trans
    (le_self_add.trans le_self_add)
  exact ⟨Xr,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans ((laws hR).between Root LB M.2) PR)⟩


theorem cube_wall_successor_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (H : CubeHost R a) (X : x<a)
    (Readback : ∀ b<a,HighHost R b→CubeHost R b)
    (Room : CubeRoom R a (kappaVal R (x+1))) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b (kappaVal R x) := by
  have AA := H.1.trans_lt (nativeChainIndex_lt_A 1)
  rw [kappaVal_succ hR (((NativeMuFirstLevel.eps_limit H.2.1 (one_lt_of_eps H.2.1).pos).add_one_lt X).trans AA)] at Room
  intro z Z
  obtain ⟨b,Zb,Ba,B,Q⟩ := cube_room_successor_reflects hR H Readback (lhVal_mem (X.trans AA)) Room z Z
  exact ⟨b,Zb,Ba,B,cube_room_mono Q (kappaVal_le_lhVal hR (X.trans AA))⟩

theorem cube_position_bound {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B≤nativeChainIndex 1)
    (Read : ∀ b≤B,HighHost R b→b∈Set.range cubeFamily) :
    ∀ η : O,∀ {a i : O}, a≤B → CubeHost R a → cubeFamily i=a → η < a →
    CubeRoom R a (kappaVal R η) → η=0 ∨ (0 < i ∧ (ω:O)^η∣i) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro a i AB H Ei L W
    let F := cube_family_normal
    have AA := H.1.trans_lt (nativeChainIndex_lt_A 1)
    have Readback (b) (B : b<a) (T : HighHost R b) : CubeHost R b := by
      obtain ⟨j,J⟩ := Read b (B.le.trans AB) T
      rw [←J]
      exact cube_family_admitted hR (J.trans_le (B.le.trans (AB.trans BH)))
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨r,rfl⟩|Lim
    · exact Or.inl rfl
    · have RL := (Order.lt_succ r).trans L
      rw [Order.succ_eq_add_one] at W ⊢
      have G := cube_wall_successor_reflects hR H RL Readback W
      have P : 0 < i := by
        obtain ⟨b,_,Ba,Hb,_⟩ := G 0 (one_lt_of_eps H.2.1).pos
        obtain ⟨j,J⟩ := Read b (Ba.le.trans AB) (cubeHost_high Hb)
        exact zero_le.trans_lt (F.strictMono.lt_iff_lt.1 (J.trans_lt (Ba.trans_eq Ei.symm)))
      refine Or.inr ⟨P,opow_succ_dvd_of_cofinal ?_⟩
      intro j J
      have JB : cubeFamily j<a := (F.strictMono J).trans_eq Ei
      obtain ⟨b,Zb,Ba,Hb,Rb⟩ := G (max (cubeFamily j) r) (max_lt JB RL)
      obtain ⟨k,K⟩ := Read b (Ba.le.trans AB) (cubeHost_high Hb)
      have Rb' := (le_max_right (cubeFamily j) r).trans_lt Zb
      have R := IH r (Order.lt_succ r) (Ba.le.trans AB) Hb K Rb' Rb
      refine ⟨k,F.strictMono.lt_iff_lt.1 ((le_max_left (cubeFamily j) r).trans_lt (Zb.trans_eq K.symm)),
        F.strictMono.lt_iff_lt.1 (K.trans_lt (Ba.trans_eq Ei.symm)),?_⟩
      rcases R with rfl|⟨_,V⟩
      · rw [opow_zero]; exact one_dvd _
      · exact V
    · have A (r : O) (RL : r<η) : r=0 ∨ (0 < i ∧ (ω:O)^r∣i) :=
        IH r RL AB H Ei (RL.trans L) (cube_room_mono W (kappaVal_strictMono hR RL (L.trans AA)).le)
      have P : 0 < i := by
        rcases A 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with Z|⟨P,_⟩
        · exact (one_ne_zero Z).elim
        · exact P
      refine Or.inr ⟨P,opow_dvd_of_forall_lt fun r R=>?_⟩
      rcases A (r+1) (Lim.add_one_lt R) with Z|⟨_,D⟩
      · exact ((lt_add_one r).trans_eq Z).not_ge zero_le |>.elim
      · exact D

theorem cube_upper_of_earlier_readback {R : Rows} (hR : presents (·≤2) false R)
    {i : O} (H : cubeFamily i≤nativeChainIndex 1) (I : i<cubeFamily i)
    (Read : ∀ b<cubeFamily i,HighHost R b→b∈Set.range cubeFamily) :
    let a := cubeFamily i
    muVal R a=ackQ a ∧ lhVal a≤ackPeak R a+lhVal (logend i) := by
  let a := cubeFamily i
  have F := cube_family_admitted hR H
  have E := F.2.1
  have A := H.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H E
  have Reads (b : O) (B : b≤a) (J : HighHost R b) : b∈Set.range cubeFamily := by
    rcases B.lt_or_eq with L|rfl
    · exact Read b L J
    · exact ⟨i,rfl⟩
  have C {η : O} (L : η < a) (U : CubeRoom R a (kappaVal R η)) :
      η=0 ∨ (0 < i ∧ (ω:O)^η∣i) :=
    cube_position_bound hR H Reads η le_rfl F rfl L U
  refine ⟨F.2.2.antisymm' (le_of_not_gt fun T=>?_),?_⟩
  · have J := Lim.add_one_lt I
    have W := (kappaVal_strictMono hR J A).trans_eq K
    obtain ⟨P,D⟩ := (C J ((cube_all_room_iff hR F).1 T _ W)).resolve_left (lt_add_one i).bot_lt.ne'
    exact (lt_add_one i).not_ge ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd P.ne' D))
  · let d := logend i
    have D := (Wilken2021.logend_le_self i).trans_lt I
    have J := Lim.add_one_lt D
    by_contra! W
    have U : CubeRoom R a (kappaVal R (d+1)) := by
      refine ⟨(kappaVal_strictMono hR J A).trans_eq K,?_⟩
      rw [kappaVal_succ hR (J.trans A),←add_assoc]
      exact add_one_le_of_lt W
    obtain ⟨P,Dv⟩ := (C J U).resolve_left (lt_add_one d).bot_lt.ne'
    exact (lt_add_one d).not_ge ((positive_last_exponent_divisibility P).1 Dv)

#print axioms cube_position_bound
#print axioms cube_upper_of_earlier_readback
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRank
