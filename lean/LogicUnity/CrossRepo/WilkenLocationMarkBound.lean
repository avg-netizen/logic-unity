import LogicUnity.CrossRepo.WilkenLocationMarker

/-!
# A transfinite word forces its last mark beyond the indicated grid

Adapted from `DotWilkenBridgeMixedRoomRead` using the post-diagonal
coefficient bound and local divisor theorem of A-R2097.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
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

theorem post_marked_grid {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ e endGrid : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (W : ω≤Δ) (B : Δ<b) (Low : diagonalPower b≤muVal R b)
    (Small : muVal R b≤postMixedIndex b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(diagonalExp b+c)≤s) (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ+b*(diagonalExp b+(c+wordValue w))≤endGrid := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,GB⟩,Last,Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have D1 : Δ+1<b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt B
    have U : postMixedIndex b Δ<postMixedIndex b (Δ+1) := by
      unfold postMixedIndex
      rw [postMixedExp_eq_diagonal_add,postMixedExp_eq_diagonal_add]
      exact (isNormal_opow one_lt_omega0).strictMono ((add_lt_add_iff_left _).2 (lt_add_one Δ))
    have JL := grid_coeff_below_later_transfinite_diagonal_mode hR AA E
      (W.trans (lt_add_one Δ).le) D1 Low (Small.trans_lt U) Q PP.1 J
    rw [postMixedExp_eq_diagonal_add,←add_assoc] at JL
    have JL := lt_add_one_iff.1 JL
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : diagonalExp b+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : diagonalExp b≤diagonalExp b+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d≤Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have Ud : u∈u::w := List.mem_cons_self
    have Div := post_grid_rank_seed_forces_local_divisor hR AA E K Q D (zero_le.trans_lt CD)
      (DL.trans_lt B) (Exps u Ud) J RP RT PT (TE.trans EW) G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(diagonalExp b+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(diagonalExp b+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ+b*(diagonalExp b+(c+((ω:O)^u.1+wordValue w)))≤endGrid
    rw [←add_assoc c ((ω:O)^u.1) (wordValue w)]
    by_cases L : w=[]
    · rw [L,wordValue,add_zero,←Last L,Jb,D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))

#print axioms post_marked_grid
end
end LogicUnity.CrossRepo.WilkenLocation
