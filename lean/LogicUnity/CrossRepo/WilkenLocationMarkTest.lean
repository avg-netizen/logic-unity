import LogicUnity.CrossRepo.WilkenLocationMarkRead
import LogicUnity.CrossRepo.WilkenLocationFinite

/-!
# Reading and transporting the mark in a transfinite mode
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

theorem read_mark_support {R : Rows} {x p t : O} {w : List Tag} (N : w≠[])
    (H : ReadMark R w x p t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→ReadMark R w (f x) (f p) (f t) := by
  obtain ⟨s,S,P⟩ := H
  have XS := (post_fan_root_and_rows (n:=0) S).1.le
  have ST := word_read_start_le (mark_read_to_word P)
  obtain ⟨U,X,_,T,Y,B,F⟩ := mark_read_support XS P
  obtain ⟨V,_,_,D,G⟩ := post_fan_support (n:=0) S
  have i {v} (h : v∈U) : v∈U∪V := Finset.mem_union_left _ h
  have j {v} (h : v∈V) : v∈U∪V := Finset.mem_union_right _ h
  refine ⟨U∪V,i X,i (Y N),i T,?_,?_⟩
  · intro y A
    rcases Finset.mem_union.1 A with A|A
    · exact B y A
    · exact ⟨(D y A).1,(D y A).2.trans ST⟩
  · intro f C
    exact ⟨f s,G f ⟨(fun p U q V=>C.1 p (j U) q (j V)),
      (fun p U q V=>C.2.1 p (j U) q (j V)),(fun p U q V=>C.2.2 p (j U) q (j V))⟩,
      F f ⟨(fun p U q V=>C.1 p (i U) q (i V)),
      (fun p U q V=>C.2.1 p (i U) q (i V)),(fun p U q V=>C.2.2 p (i U) q (i V))⟩⟩

theorem read_mark_lower {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (W : ω≤wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {b ξ p t : O} (D : wordValue w<b) (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (Cut : phaseIndex b 0 ≤ muVal R b) (Q : ξ≤muVal R b) (U : t≤lhVal b)
    (H : ReadMark R w (nuVal R b ξ) p t) :
    mode b (wordValue w)≤muVal R b ∧
      (muVal R b=mode b (wordValue w) → nuVal R b ξ+baseGrid b (wordValue w)≤p) := by
  obtain ⟨s,S,P⟩ := H
  obtain ⟨Low,j,J,JP⟩ := fan_diagonal hR (n:=0) BH E Cut Q S
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have Base : nuVal R b ξ+b*(diagonalExp b+0)≤s := by
    rw [J,K,add_zero]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (le_self_add.trans (le_self_add.trans JP)) b)
  have N : w≠[] := by
    intro L
    rw [L,wordValue] at W
    exact omega0_pos.not_ge W
  have X (u) (h : u∈w) : u.1<b :=
    ((Ordinal.right_le_opow u.1 one_lt_omega0).trans (tag_pow_le_word_value h)).trans_lt D
  rw [mode_infinite _ W,baseGrid,indexExp_infinite _ W]
  constructor
  · by_contra! Small
    have L := post_low_cap_word_bounds hR BH E W D Low Small Q U
      N Desc Rank X (c:=0) (fun _ _=>dvd_zero _) Base (mark_read_to_word P)
    rw [zero_add] at L
    exact (lt_irrefl _ L)
  · intro EQ
    have V := post_marked_grid hR BH E W D Low EQ.le Q U
      N Desc Rank X (c:=0) (fun _ _=>dvd_zero _) Base P
    rwa [postMixedExp_eq_diagonal_add,←zero_add (wordValue w)]

#print axioms read_mark_support
#print axioms read_mark_lower
end
end LogicUnity.CrossRepo.WilkenLocation
