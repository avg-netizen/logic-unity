import LogicUnity.CrossRepo.DotWilkenLimitInnerAnchor
import LogicUnity.CrossRepo.DotWilkenFinitePlanesRanges
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalAnchor
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalWall
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenPostLimitVertexForward
open DotWilkenThirdDiagonalForward (position_le_coordinate)
open DotWilkenThirdDiagonalGrid
open DotWilkenLimitInnerRank
open DotWilkenLimitInnerPacket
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

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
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
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)





open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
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
open DotWilkenBridgeStackedRoofGeometry (Cell)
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
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder

open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open RnCarlsonRecurrence
open RnCarlsonRecurrence RnCanonicalValueLimit RnCarlsonIncompressible Proofs.N61 Proofs.N27



theorem veblen_mode_next {f : O→O} (N : IsNormal f) (δ a : O) :
   a∈Set.range (veblenWith f (δ+1)) ↔ veblenWith f δ a=a := by
  constructor
  · intro H
    exact (mem_range_veblenWith N (lt_add_one δ).bot_lt.ne').1 H δ (lt_add_one δ)
  · intro F
    apply (mem_range_veblenWith N (lt_add_one δ).bot_lt.ne').2
    intro q L
    rcases (lt_add_one_iff.1 L).lt_or_eq with L|rfl
    · exact (mem_range_veblenWith N (zero_le.trans_lt L).ne').1
        (show a∈Set.range (veblenWith f δ) from ⟨a,F⟩) q L
    · exact F

theorem limit_mode_forward {R : Rows} (hR : presents (·≤2) false R)
    {c B : O} (CL : IsSuccLimit c) (BA : B<A) {f : O→O} (F : IsNormal f)
    (Base : ∀ a≤B,OuterHost c R a→a∈Set.range f) :
    ∀ δ a : O,a≤B→ArbHost c R δ a→a∈Set.range (veblenWith f δ) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    rintro a AB ⟨CP,CA,D,AH,E,Q⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨γ,rfl⟩|L
    · rw [veblenWith_zero]
      apply Base a AB
      exact (arb_base_iff hR).1 ⟨CP,CA,D,AH,E,Q⟩
    · have J := Order.lt_succ γ
      obtain ⟨M⟩ := all_limit_arb_markers hR CL (CA.trans_le AB |>.trans BA)
        (J.trans D |>.trans_le AB |>.trans BA)
      have S := (arbMode_next hR (c:=c) (δ:=γ) AH E).1
        (by simpa only [←Order.succ_eq_add_one] using Q)
      have H0 : ArbHost c R γ a := ⟨CP,CA,J.trans D,AH,E,S.le⟩
      obtain ⟨i,I⟩ := IH γ J a AB H0
      obtain ⟨k,_,⟨e⟩⟩ := DotWilkenLimitInnerRank.exists_cycle_order c R γ a
      let b : ArbCycleUpTo c R γ a := ⟨a,le_rfl,H0⟩
      have P : (e b).1=a := (DotWilkenLimitInnerRank.cycle_overshoot_iff_position_eq_base hR CL M e b).1 S
      have Fn := (isNormal_veblenWith F γ).strictMono
      have PI := position_le_coordinate Fn b e I (fun u UA H=>IH γ J u (UA.trans AB) H)
      have IA : i≤a := (Fn.id_le i).trans_eq I
      have Eq := IA.antisymm (P ▸ PI)
      rw [Order.succ_eq_add_one]
      exact (veblen_mode_next F γ a).2 (Eq ▸ I)
    · apply (mem_range_veblenWith F L.pos.ne').2
      intro γ J
      have K := L.add_one_lt J
      exact (veblen_mode_next F γ a).1 (IH (γ+1) K a AB
        ⟨CP,CA,K.trans D,AH,E,((arbMode_strict c a) K).le.trans Q⟩)

theorem outer_successor_forces_arithmetic {R : Rows} (hR : presents (·≤2) false R)
    {c B a : O} (CL : IsSuccLimit c) (BA : B<A) (AB : a≤B)
    {f : O→O} (F : IsNormal f) (F0 : 0<f 0)
    (Base : ∀ a≤B,OuterHost c R a→a∈Set.range f)
    (H : OuterHost (c+1) R a) :
    a∈Set.range (deriv (fun d=>veblenWith f d 0)) := by
  obtain ⟨_,CA,AH,E,Q⟩ := H
  have cA := (lt_add_one c).trans CA
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have L (δ : O) (D : δ<a) : veblenWith f δ 0≤a := by
    have J : arbExp c a δ≤movingExp a (c+1) := by
      rw [limit_arb_admission CL,moving_exp_succ]
      exact (add_le_add_iff_left _).2 D.le
    have P : ArbHost c R δ a := ⟨CL.pos,cA,D,AH,E,
      ((isNormal_opow one_lt_omega0).monotone J).trans Q⟩
    obtain ⟨i,I⟩ := limit_mode_forward hR CL BA F Base δ a AB P
    exact ((isNormal_veblenWith F δ).monotone zero_le).trans_eq I
  let N := isNormal_veblenWith_zero F F0
  apply (mem_range_deriv N).2
  apply (N.strictMono.id_le a).antisymm'
  rw [N.apply_of_isSuccLimit Lim]
  exact Ordinal.iSup_le (fun δ=>L δ.1 δ.2)

#print axioms limit_mode_forward
#print axioms outer_successor_forces_arithmetic
end
end LogicUnity.CrossRepo.DotWilkenPostLimitVertexForward
