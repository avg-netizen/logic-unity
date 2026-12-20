import LogicUnity.CrossRepo.DotWilkenThirdDiagonalSupport

/-!
# Recover the base, room, and a cell from a finite test

The two seed maps follow `DotWilkenBridgeMixedRoomNormalize`.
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

theorem packet_normalizes {R : Rows} {n : ℕ} (hR : presents (·≤2) false R)
    {a δ : O} (M : BandMarker n R δ)
    {guard u x t r : O} {Y Z : Finset O} (Guard : δ≤guard) (Gr : r≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : u<x) (H : Packet M Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ (b<a → BandHost n R δ b ∧ bandRoom n R b δ r) ∧
      (∃ p q,u<p ∧ q<t ∧ R 2 p q ∧ Cell R p q b) := by
  obtain ⟨p,Read,RT,⟨f,FY,BY⟩,g,G,GB⟩ := H
  obtain ⟨XP',PT,_,y,z,s,d,F,DT⟩ := M.bounds Read
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F) DT RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  obtain ⟨BH,E,Cut⟩ := N.phase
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
  have DA := Guard.trans_lt Gbound
  refine ⟨b,N.base_lt,Gbound,?_,N.cell⟩
  intro _
  obtain ⟨U,_,_,_,Bounds,Map⟩ := M.support Read
  have Read' : M.test v (p-k) (t-k) := by
    rw [show v=x-k from N.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Q,Low⟩ := M.read DA BH E Cut N.admitted N.endpoint Read'
  refine ⟨⟨DA,BH,E,Q⟩,?_⟩
  rcases Q.lt_or_eq with High|Exact
  · exact bandHigher_all_room hR BH E DA High (Gr.trans_lt Gbound)
  · have P0 := M.bounds Read'
    obtain ⟨_,G0⟩ := band_terminal_grid hR BH E DA Exact.symm N.admitted (Low Exact.symm) P0.2.2.1
    have DD := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 P0.2.2.1).2
    have FX := seed_map_through_local_chart L FY (fun u U=>⟨XP.trans (BY u U).1.le,(BY u U).2⟩)
    have FB (u) (U : u∈Y) : p-k<f u-k ∧ f u-k≤t-k := by
      exact ⟨(L p (f u) XP PT (XP.trans (BY u U).1.le) (BY u U).2).1.2 (BY u U).1,
        L.le (XP.trans (BY u U).1.le) (BY u U).2 le_rfl⟩
    have Cap : (t-k)-(p-k)<b := (add_lt_add_iff_left (p-k)).1
      ((Ordinal.add_sub_cancel_of_le P0.2.1).trans_lt
        (N.endpoint.trans_lt ((bandWall_before_next_cell hR BH E DA Exact.symm).trans_eq
          (congrArg (·+b) G0.symm))))
    have R := seeded_rank_read_inside_any_grid_cell hR AA E K DD P0.2.1 Cap FX FB RankY
    refine ⟨R.trans_lt Cap,?_⟩
    rw [←G0]
    exact (((add_le_add_iff_left _).2 R).trans_eq (Ordinal.add_sub_cancel_of_le P0.2.1)).trans N.endpoint

#print axioms packet_normalizes
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalPackets
