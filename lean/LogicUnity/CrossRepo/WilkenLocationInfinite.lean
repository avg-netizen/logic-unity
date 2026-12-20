import LogicUnity.CrossRepo.WilkenLocationMarkTest
import LogicUnity.CrossRepo.WilkenLocationThrough

/-!
# The transfinite test and uniform supply of marked tests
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

theorem infinite_marker {R : Rows} (hR : presents (·≤2) false R)
    {δ : O} (W : ω≤δ) (D : δ<A) : Nonempty (Marker R δ) := by
  obtain ⟨u,w,UP,rfl,Desc,Rank,Seeds⟩ := canonical_marked_word hR W D
  have N := List.cons_ne_nil u w
  refine ⟨⟨ReadMark R (u::w),?_,read_mark_support N,?_,?_,?_⟩⟩
  · rintro x p t ⟨s,C,F⟩
    obtain ⟨SP,PT,RP⟩ := mark_read_gives_grid N F
    have XS := (post_fan_root_and_rows (n:=0) C).1
    obtain ⟨y,z,q,d,r,H,DR,RS,_⟩ := C
    exact ⟨XS.trans SP,PT,RP,y,z,q,d,H,(DR.trans RS).le.trans (SP.le.trans PT)⟩
  · rintro a r ⟨B,AH,E,Q⟩ L _
    rw [mode_infinite _ W] at Q
    obtain ⟨s,C,F⟩ := actual_read_mark hR AH E UP B Q Seeds
    rw [crest,baseGrid,mode_infinite _ W,indexExp_infinite _ W]
    refine ⟨s,C,mark_read_end_mono F ?_⟩
    rw [postMixedCrest_eq_logend Desc]
    exact (add_le_add_iff_left _).2 L
  · intro a ξ p t B AH E Cut _ Q U J
    exact read_mark_lower hR W Desc Rank B AH E Cut Q U J
  · rintro a ⟨B,AH,E,Q⟩
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have L := (lhVal_lt_kappaVal_of_lt hR
      ((Wilken2021.logend_le_self _).trans_lt B) AA).trans_eq K
    rw [mode_infinite _ W] at Q
    have U := (actual_post_word_packet hR AH E UP B Q Seeds ∅ (by simp)).2.1
    rw [postMixedCrest_eq_logend Desc] at U
    exact ⟨L,by rw [crest,baseGrid,mode_infinite _ W,indexExp_infinite _ W];exact U⟩

theorem tested {R : Rows} (hR : presents (·≤2) false R) {cap : O} (B : cap≤A) :
    Tested R cap := by
  intro δ D
  rcases lt_or_ge δ ω with W|W
  · exact tested_omega hR δ W
  · exact infinite_marker hR W (D.trans_le B)

#print axioms infinite_marker
#print axioms tested
end
end LogicUnity.CrossRepo.WilkenLocation
