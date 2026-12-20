import LogicUnity.CrossRepo.DotWilkenThirdDiagonalWall
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalReflect

/-!
# Restart at any terminal bandMode n carrying a finite test
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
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
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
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
noncomputable section
set_option maxHeartbeats 6000000

theorem build_anchor {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (T : BandMarker n R δ) (AH : a<nativeChainIndex 1)
    (E : IsEps a) (D : δ<a) (MU : muVal R a=bandMode n a δ)
    {ι : Type} {F : ι→O} (FL : ∀ i,F i<a) (Cof : ∀ b<a,∃ i,b<F i)
    (Seeds : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  let H : BandHost n R δ a := ⟨D,AH.le,E,MU.ge⟩
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨z,ZA,r,RA,RC,RB,W,NoEarly⟩ := last_room hR T H MU
  let c := max δ (max z r)
  have ca : c<a := max_lt D (max_lt ZA RA)
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans AA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨Z,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  obtain ⟨v,VP,Packet0⟩ := DotWilkenThirdDiagonalPackets.actual_packet hR T H RB W Y Z
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB
  obtain ⟨P,XP,TP,PV,Exact,Bare⟩ := DotWilkenThirdDiagonalPackets.sampled_packet hR Packet0
  have CR : r≤c := (le_max_right z r).trans (le_max_right δ _)
  have Loft (u e : O) (EH : e<nativeChainIndex 1) (X : Head P R u e) :
      ∃ b<e,a≤b ∧ ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y b := by
    obtain ⟨x,X,PX⟩ := X
    obtain ⟨b,BE,CB,U,Cell⟩ := DotWilkenThirdDiagonalPackets.packet_normalizes hR T
      (le_max_left _ _) CR c1A EH X (Exact x e PX) YR ZR
    have Ge : a≤b := le_of_not_gt fun BA=>NoEarly b
      (((le_max_left z r).trans (le_max_right δ _)).trans_lt CB) BA (U BA).1 (U BA).2
    exact ⟨b,BE,Ge,Cell⟩
  exact anchor_seed_from_layer_loft hR AH E XP TP Bare Loft FL Cof Seeds
    ⟨_,W.2,v,VP,PV⟩

#print axioms build_anchor
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalRecurrence
