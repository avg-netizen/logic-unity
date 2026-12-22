import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeRead
import LogicUnity.CrossRepo.DotWilkenNonweakPhaseNormalize
import LogicUnity.CrossRepo.DotWilkenBinaryPhaseBadge
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Binary phase geometry: the outer term is zero. -/

namespace LogicUnity.CrossRepo.DotWilkenQuaternaryCubePacket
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


open DotWilkenQuaternaryCubeGeometry DotWilkenQuaternaryCubeRead
open DotWilkenAckermannEndpointRaw (DoubleGrid double_grid_support double_grid_read ackExp)
open DotWilkenAckermannEndpointExact (ackQ ackPeak)
open DotWilkenAckermannFirstLocation (HighHost)

def CubeRoof (R : Rows) (x p t : O) : Prop :=
  x<p ∧ p≤t ∧ DoubleGrid R x p ∧ R 1 x t

theorem cubeRoof_support {R : Rows} {x p t : O} (W : CubeRoof R x p t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→CubeRoof R (f x) (f p) (f t) := by
  obtain ⟨U,X,P,B,F⟩ := double_grid_support W.2.2.1
  have J {q} (H : q∈U) : q∈insert t U := Finset.mem_insert_of_mem H
  have T : t∈insert t U := Finset.mem_insert_self _ _
  refine ⟨insert t U,J X,J P,T,?_,?_⟩
  · intro y Y
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨W.1.le.trans W.2.1,le_rfl⟩
    · exact ⟨(B _ Y).1,(B _ Y).2.trans W.2.1⟩
  · intro f G
    exact ⟨G.1 _ (J X) _ (J P) W.1,cover_mono_le G (J P) T W.2.1,
      F f (cover_restrict G (fun _ H=>J H)),G.2.1 _ (J X) _ T W.2.2.2⟩

variable {R : Rows}
def SignedCubePacket (Y Z : Finset O) (x t : O) : Prop :=
  ∃ p,CubeRoof R x p t ∧
    (∃ f : O→O,SeedMap R Y f ∧ ∀ u∈Y,p<f u ∧ f u≤t) ∧
    (∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤t)

theorem signedCube_support {t x : O} {Y Z : Finset O}
    (J : SignedCubePacket (R:=R) Y Z x t) :
    ∃ D : Finset O,x∈D ∧ t∈D ∧ (∀ p∈D,x≤p ∧ p≤t) ∧
      (∀ f : O→O,IsCovering R D f→ SignedCubePacket (R:=R) Y Z (f x) (f t)) := by
  obtain ⟨p,W,⟨f,FY,BY⟩,g,G,Q⟩ := J
  have xp := W.1
  obtain ⟨U,UX,UP,UT,UB,M⟩ := cubeRoof_support W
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

theorem actual_signedCube (hR : presents (·≤2) false R) 
    {a r : O} (H : CubeHost R a) (W : CubeRoom R a r)
    (Y Z : Finset O) (YB : ∀ y∈Y,0<y ∧ y≤r) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    ∃ x,0<x ∧ SignedCubePacket (R:=R) Y Z x (ackPeak R a+r) := by
  obtain ⟨AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (ackQ a)
  let p := ackPeak R a
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have DV : a∣v := (congrArg (fun x : O=>x∣v) K).mp V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right a _)
  refine ⟨v,vp,p,⟨lt_add_of_pos_right _ (mul_pos a1.pos (lt_add_of_pos_right _ (zero_lt_two : (0:O)<2)).bot_lt),
    le_self_add,cube_peak_realize hR AH E Q,
    bar_rowone hR a1 AA ai Q (cube_room_bar hR ⟨AH,E,Q⟩ W
      (le_self_add.trans le_self_add) le_rfl)⟩,
    ⟨(p+·),shift_positive_seed_at_grid hR AA E K DP
      (fun y U=>⟨(YB y U).1,(YB y U).2.trans_lt W.1⟩),?_⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1,(add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z U
    have V0 : a≤a*(ackExp a+2) := by
      simpa only [mul_one] using mul_le_mul_right
        (one_le_iff_pos.2 ((zero_lt_two : (0:O)<2).trans_le le_add_self)) a
    exact ⟨lt_add_of_pos_right _ (ZB z U).1,
      ((add_le_add_iff_left _).2 ((ZB z U).2.le.trans V0)).trans le_self_add⟩


theorem signedCube_normalizes (hR : presents (·≤2) false R)
    {a : O} (Readback : ∀ b<a,HighHost R b→CubeHost R b)
    {guard u x t r : O} {Y Z : Finset O} (Gr : r≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : u<x) (H : SignedCubePacket (R:=R) Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ (b<a → CubeHost R b ∧ CubeRoom R b r) := by
  obtain ⟨p,Read,⟨f,FY,BY⟩,g,G,GB⟩ := H
  have RO := Read
  obtain ⟨XP',PT,Double,RT⟩ := Read
  obtain ⟨⟨s,c,j,C,SP,CJ,JP,_,_,_,_⟩,_⟩ := Double
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SP.trans (CJ.trans JP)).le |>.trans PT) RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  have BH : b≤nativeChainIndex 1 := (N.base_lt.trans TH).le
  have E := N.phase.2.1
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have XP := XP'.le
  have XT := XP.trans PT
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-k≤t-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard<b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  refine ⟨b,N.base_lt,Gbound,?_⟩
  intro BA
  obtain ⟨U,_,_,_,Bounds,Map⟩ := cubeRoof_support RO
  have Read' : CubeRoof R v (p-k) (t-k) := by
    rw [show v=x-k from N.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  have Hi := double_grid_read hR BH E N.phase.2.2 N.admitted Read'.2.2.1
  have Cb := Readback b BA Hi
  refine ⟨Cb,?_⟩
  rcases Cb.2.2.lt_or_eq with High|Exact
  · exact cube_room_of_strict hR BH E High (Gr.trans_lt Gbound)
  · have Dp := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 Read'.2.2.1.2
    have G0 : p-k=ackPeak R b := (cube_grid_exact hR BH E Exact.symm N.admitted Read'.2.2.1).2
    have FX := seed_map_through_local_chart L FY (fun u U=>⟨XP.trans (BY u U).1.le,(BY u U).2⟩)
    have FB (u) (U : u∈Y) : p-k<f u-k ∧ f u-k≤t-k := by
      exact ⟨(L p (f u) XP PT (XP.trans (BY u U).1.le) (BY u U).2).1.2 (BY u U).1,
        L.le (XP.trans (BY u U).1.le) (BY u U).2 le_rfl⟩
    obtain ⟨s,S,W⟩ := cube_terminal_geometry hR BH E Exact.symm
    have Cap : (t-k)-(p-k)<b := (add_lt_add_iff_left (p-k)).1
      ((Ordinal.add_sub_cancel_of_le Read'.2.1).trans_lt
        (N.endpoint.trans_lt (W.trans_lt (G0.symm ▸ (add_lt_add_iff_left _).2 S))))
    have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K Dp.2 Read'.2.1 Cap FX FB RankY
    refine ⟨R0.trans_lt Cap,?_⟩
    rw [←G0]
    exact (((add_le_add_iff_left _).2 R0).trans_eq (Ordinal.add_sub_cancel_of_le Read'.2.1)).trans N.endpoint

theorem reflect_signedCube {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {Y Z : Finset O}
    (H : R 1 a L) (T : t<L) (J : ∃ x,0<x ∧ SignedCubePacket (R:=R) Y Z x t) :
    ∃ e<a,∃ x,0<x ∧ SignedCubePacket (R:=R) Y Z x e := by
  obtain ⟨x,X,P⟩ := J
  obtain ⟨D,DX,DT,B,F⟩ := signedCube_support P
  let D' := insert (0:O) D
  have I {p : O} (h : p∈D) : p∈D' := Finset.mem_insert_of_mem h
  have V (p : O) (U : p∈D') : p<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B p U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H V
  have Z0 : (0:O)∈D' := Finset.mem_insert_self _ _
  have f0 := (FL _ Z0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ Z0 _ (I DX) X
  exact ⟨f t,FA _ (I DT),f x,fx,F f ⟨(fun p U q V=>C.1 p (I U) q (I V)),
    (fun p U q V=>C.2.1 p (I U) q (I V)),(fun p U q V=>C.2.2 p (I U) q (I V))⟩⟩

theorem cube_room_successor_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (H : CubeHost R a)
    (Readback : ∀ b<a,HighHost R b→CubeHost R b)
    (RC : r∈canonicalRange 2) (W : CubeRoom R a (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ CubeHost R b ∧ CubeRoom R b r := by
  intro z ZA
  have ⟨AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let c := max z r
  have ca : c<a := max_lt ZA ((lt_add_one r).trans W.1)
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have J := actual_signedCube hR H ((show CubeRoom R a r from ⟨(lt_add_one r).trans W.1,((add_le_add_iff_left _).2 (lt_add_one r).le).trans W.2⟩)) Y V
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) VB
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  have TL : ackPeak R a + r < lhVal a :=
    ((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le W.2
  obtain ⟨t,TA,x,X,P⟩ := reflect_signedCube hR Reach TL J
  obtain ⟨b,BT,CB,V⟩ := signedCube_normalizes hR Readback (le_max_right z r) (c1.trans AA) (TA.trans_le AH) X P YR VR
  exact ⟨b,(le_max_left z r).trans_lt CB,BT.trans TA,V (BT.trans TA)⟩




#print axioms signedCube_normalizes
#print axioms cube_room_successor_reflects
end
end LogicUnity.CrossRepo.DotWilkenQuaternaryCubePacket
