import LogicUnity.CrossRepo.DotWilkenThirdDiagonalNormalize

/-!
# An extra step at the wall forces cofinal room below
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalPackets
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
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

theorem reflect_packet {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a t L δ : O} {M : BandMarker n R δ} {Y Z : Finset O}
    (H : R 1 a L) (T : t<L) (J : ∃ x,0<x ∧ Packet M Y Z x t) :
    ∃ e<a,∃ x,0<x ∧ Packet M Y Z x e := by
  obtain ⟨x,X,P⟩ := J
  obtain ⟨D,DX,DT,B,F,_⟩ := packet_support P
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

theorem room_successor_reflects {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ r : O} (M : BandMarker n R δ) (H : BandHost n R δ a)
    (RC : r∈canonicalRange 2) (Floor : lhVal (logend δ)≤r) (W : bandRoom n R a δ (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ BandHost n R δ b ∧ bandRoom n R b δ r := by
  intro z ZA
  have ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let c := max δ (max z r)
  have ca : c<a := max_lt D (max_lt ZA ((lt_add_one r).trans W.1))
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have J := actual_packet hR M H Floor (band_room_mono W (lt_add_one r).le) Y V
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) VB
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  have TL : bandCrest n R a δ + r < lhVal a :=
    ((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le W.2
  obtain ⟨t,TA,x,X,P⟩ := reflect_packet hR Reach TL J
  obtain ⟨b,BT,CB,V,_⟩ := packet_normalizes hR M (le_max_left _ _)
    ((le_max_right z r).trans (le_max_right δ _)) (c1.trans AA) (TA.trans_le AH) X P YR VR
  exact ⟨b,((le_max_left z r).trans (le_max_right δ _)).trans_lt CB,BT.trans TA,V (BT.trans TA)⟩

#print axioms reflect_packet
#print axioms room_successor_reflects
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalPackets
