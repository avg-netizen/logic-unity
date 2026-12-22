import LogicUnity.CrossRepo.DotWilkenLeadingInnerMarker
import LogicUnity.CrossRepo.DotWilkenCubeOuterBadge
import LogicUnity.CrossRepo.DotWilkenCubeInnerBadge
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeLocation
import LogicUnity.CrossRepo.DotWilkenNonweakPhaseNormalize
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerPacket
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


open DotWilkenCubeInnerGeometry DotWilkenCubeInnerRooms DotWilkenCubeInnerRead DotWilkenCubeInnerBadge
open DotWilkenQuaternaryCubeLocation (high_iff_cube_host)
open DotWilkenAckermannEndpointRaw (ackExp double_grid_read)
open DotWilkenAckermannEndpointExact (ackQ)


open DotWilkenCubeOuterRaw DotWilkenCubeOuterGrid DotWilkenCubeOuterRoom DotWilkenCubeOuterBadge

open DotWilkenLeadingInnerMode DotWilkenLeadingInnerGrid DotWilkenLeadingInnerRoom DotWilkenLeadingInnerMarker
open DotWilkenMixedLeadingGeometry
variable {R : Rows} {k c δ : O}
def SignedLeadingPacket (M : LeadingMarker k c R δ) (Y Z : Finset O) (x t : O) : Prop :=
  ∃ p,M.test x p t ∧
    (∃ f : O→O,SeedMap R Y f ∧ ∀ u∈Y,p < f u ∧ f u ≤ t) ∧
    (∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x < g u ∧ g u ≤ t)

theorem signedLeading_support {t x : O} {P : LeadingMarker k c R δ} {Y Z : Finset O}
    (J : SignedLeadingPacket P Y Z x t) :
    ∃ D : Finset O,x∈D ∧ t∈D ∧ (∀ p∈D,x ≤ p ∧ p ≤ t) ∧
      (∀ f : O→O,IsCovering R D f→ SignedLeadingPacket P Y Z (f x) (f t)) := by
  obtain ⟨p,W,⟨f,FY,BY⟩,g,G,Q⟩ := J
  obtain ⟨xp,_,_,_⟩ := P.bounds W
  obtain ⟨U,UX,UP,UT,UB,M⟩ := P.support W
  let S := (U ∪ Z.image g) ∪ Y.image f
  have I {p : O} (P : p∈U) : p∈S := Finset.mem_union_left _ (Finset.mem_union_left _ P)
  have gS (u) (U : u∈Z) : g u∈S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have fS (u) (U : u∈Y) : f u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  refine ⟨S,I UX,I UT,?_,?_⟩
  · intro u U0
    simp only [S,Finset.mem_union,Finset.mem_image] at U0
    rcases U0 with ((U0|⟨u,U0,rfl⟩)|⟨u,U0,rfl⟩)
    · exact UB _ U0
    · exact ⟨(Q _ U0).1.le,(Q _ U0).2⟩
    · exact ⟨xp.le.trans (BY _ U0).1.le,(BY _ U0).2⟩
  · intro h C
    refine ⟨h p,M h (cover_restrict C (fun _ U=>I U)),⟨h∘f,cover_compose_seed C FY fS,?_⟩,
      h∘g,cover_compose_seed C G gS,?_⟩
    · intro u U
      exact ⟨C.1 _ (I UP) _ (fS u U) (BY u U).1,cover_mono_le C (fS u U) (I UT) (BY u U).2⟩
    · intro u U
      exact ⟨C.1 _ (I UX) _ (gS u U) (Q u U).1,cover_mono_le C (gS u U) (I UT) (Q u U).2⟩

theorem actual_signedLeading (hR : presents (· ≤ 2) false R) (M : LeadingMarker k c R δ)
    {a r : O} (H : LeadingHost k c R δ a) (L : lhVal (leadingResid k c δ) ≤ r) (W : LeadingRoom k c R a δ r)
    (Y Z : Finset O) (YB : ∀ y∈Y,0 < y ∧ y ≤ r) (ZB : ∀ z∈Z,0 < z ∧ z < a) :
    ∃ x,0 < x ∧ SignedLeadingPacket M Y Z x (leadingCrest k c R a δ+r) := by
  obtain ⟨K2,KA,CA,D,AH,E,Q⟩ := H
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (leadingMode a k c δ)
  let p := leadingCrest k c R a δ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0 < v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have DV : a∣v := (congrArg (fun x : O=>x∣v) K).mp V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right a _)
  refine ⟨v,vp,p,M.realize ⟨K2,KA,CA,D,AH,E,Q⟩ L W,
    ⟨(p+·),shift_positive_seed_at_grid hR AA E K DP
      (fun y U=>⟨(YB y U).1,(YB y U).2.trans_lt W.1⟩),?_⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1,(add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z U
    have e0 : 0 < leadingGridExp a k c δ :=
      (show 0 < headExp a k from mul_pos (mul_pos a1.pos a1.pos) KP).trans_le (le_self_add.trans (le_self_add.trans le_self_add))
    have V0 : a ≤ leadingGrid a k c δ := by
      simpa only [leadingGrid,mul_one] using mul_le_mul_right (one_le_iff_pos.2 e0) a
    exact ⟨lt_add_of_pos_right _ (ZB z U).1,
      ((add_le_add_iff_left _).2 ((ZB z U).2.le.trans V0)).trans le_self_add⟩

theorem signedLeading_normalizes (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (K2 : (2:O) ≤ k) (M : LeadingMarker k c R δ)
    {guard u x t r : O} {Y Z : Finset O} (KGuard : k ≤ guard) (CGuard : c ≤ guard) (Guard : δ ≤ guard) (Gr : r ≤ guard) (GA : guard+1 < A)
    (TH : t < nativeChainIndex 1) (X : u < x) (H : SignedLeadingPacket M Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b < t,guard < b ∧ (b < a → LeadingHost k c R δ b ∧ LeadingRoom k c R b δ r) := by
  obtain ⟨p,Read,⟨f,FY,BY⟩,g,G,GB⟩ := H
  obtain ⟨XP',PT,Rp,RT⟩ := M.bounds Read
  obtain ⟨s0,C,JP⟩ := M.anchor Read
  obtain ⟨y0,z0,w0,d0,e0,F,DE,ES,_,_⟩ := C
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y0 z0 w0 0 d0 from F)
    ((DE.trans ES).le.trans (JP.trans PT)) RT
  let b := N.a
  let sh := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  have BH : b ≤ nativeChainIndex 1 := (N.base_lt.trans TH).le
  have E := N.phase.2.1
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have XP := XP'.le
  have XT := XP.trans PT
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0 < g u-sh := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-sh ≤ t-sh := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard < b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  have KA := KGuard.trans_lt Gbound
  have CA := CGuard.trans_lt Gbound
  have DA := Guard.trans_lt Gbound
  refine ⟨b,N.base_lt,Gbound,?_⟩
  intro _
  obtain ⟨U,_,_,_,Bounds,Map⟩ := M.support Read
  have Read' : M.test v (p-sh) (t-sh) := by
    rw [show v=x-sh from N.start]
    exact Map (·-sh) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Q,Low⟩ := M.read K2 KA CA DA BH E N.phase.2.2 N.admitted N.endpoint Read'
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  refine ⟨⟨K2,KA,CA,DA,BH,E,Q⟩,?_⟩
  rcases Q.lt_or_eq with High|Exact
  · exact leading_higher_all_room hR BH E KP KA CA DA High (Gr.trans_lt Gbound)
  · have P0 := M.bounds Read'
    have Dp := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 P0.2.2.1
    have LC : (ω:O)^mixExp b k c ≤ muVal R b :=
      ((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q
    have G0 : p-sh=leadingCrest k c R b δ :=
      (leading_terminal_at_grid hR BH E K2 KA CA DA LC Exact.symm.le N.admitted (Low Exact.symm) P0.2.2.1).2.2
    have FX := seed_map_through_local_chart L FY (fun u U=>⟨XP.trans (BY u U).1.le,(BY u U).2⟩)
    have FB (u) (U : u∈Y) : p-sh < f u-sh ∧ f u-sh ≤ t-sh := by
      exact ⟨(L p (f u) XP PT (XP.trans (BY u U).1.le) (BY u U).2).1.2 (BY u U).1,
        L.le (XP.trans (BY u U).1.le) (BY u U).2 le_rfl⟩
    have W := leading_wall_before_next_cell hR BH E KP KA CA DA Exact.symm
    have Cap : (t-sh)-(p-sh) < b := (add_lt_add_iff_left (p-sh)).1
      ((Ordinal.add_sub_cancel_of_le P0.2.1).trans_lt (N.endpoint.trans_lt (G0.symm ▸ W)))
    have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K Dp.2 P0.2.1 Cap FX FB RankY
    refine ⟨R0.trans_lt Cap,?_⟩
    rw [←G0]
    exact (((add_le_add_iff_left _).2 R0).trans_eq (Ordinal.add_sub_cancel_of_le P0.2.1)).trans N.endpoint

#print axioms actual_signedLeading
#print axioms signedLeading_normalizes
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerPacket
