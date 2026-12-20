import LogicUnity.CrossRepo.DotWilkenThirdDiagonalMarkBound
import LogicUnity.CrossRepo.WilkenLocationFinite

/-!
# Reading and transporting the mark in a transfinite mode
-/

namespace LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
open DotWilkenThirdDiagonalMarkPoint
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalMarkRead DotWilkenThirdDiagonalMarkBound DotWilkenThirdDiagonalFinite DotWilkenThirdDiagonalPackets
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

theorem band_read_mark_support {R : Rows} {n : ℕ} {x p t : O} {w : List Tag} (N : w≠[])
    (H : BandReadMark n R w x p t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→BandReadMark n R w (f x) (f p) (f t) := by
  obtain ⟨s,S,P⟩ := H
  have XS := (chain_rows S).1.le
  have ST := word_read_start_le (mark_read_to_word P)
  obtain ⟨U,X,_,T,Y,B,F⟩ := mark_read_support XS P
  obtain ⟨V,_,_,D,G⟩ := chain_support S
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

open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
theorem band_read_mark_lower {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (W : ω≤wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {b ξ p t : O} {n : ℕ} (D : wordValue w<b) (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (Cut : phaseIndex b 0 ≤ muVal R b) (Q : ξ≤muVal R b) (U : t≤lhVal b)
    (H : BandReadMark n R w (nuVal R b ξ) p t) :
    bandMode n b (wordValue w)≤muVal R b ∧
      (muVal R b=bandMode n b (wordValue w) → nuVal R b ξ+bandGrid n b (wordValue w)≤p) := by
  obtain ⟨s,S,P⟩ := H
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  obtain ⟨j,J,JP⟩ := chain_grid hR AA E Q S
  have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 (chain_rows S).2.1).1
  have Low : (ω:O)^edge b (n+1)≤muVal R b := le_of_not_gt fun Small=>
    (before_edge hR AA E Cut Small Q Z J).not_ge JP.le
  have NE : w≠[] := by
    rintro rfl
    exact omega0_pos.not_ge (by simpa only [wordValue] using W)
  have Base : nuVal R b ξ+b*(edge b (n+1)+0)≤s := by
    rw [J,K,add_zero]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right JP.le _)
  have L (Small : muVal R b≤bandMode n b (wordValue w)) :
      nuVal R b ξ+bandGrid n b (wordValue w)≤p := by
    rw [bandGrid,bandExp,modeExp,if_neg W.not_gt,←zero_add (wordValue w)]
    exact band_marked_grid hR BH E W D Low Small Q U NE Desc Rank
      (fun u U=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
        (tag_pow_le_word_value U)).trans_lt D)
      (fun u _=>dvd_zero _) Base P
  refine ⟨le_of_not_gt fun S=>?_,fun M=>L M.le⟩
  have Zp := (mark_read_gives_grid NE P).2.2
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Zp
  obtain ⟨k,Kp⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
  obtain ⟨Bound,Eq⟩ := band_grid_read hR AA E D Low S.le Q PP.1 Kp
  have Lp := L S.le
  rw [bandGrid,Kp,K] at Lp
  exact S.ne (Eq (Bound.antisymm ((mul_le_mul_iff_right₀ b1.pos).1 ((add_le_add_iff_left _).1 Lp)))).2

theorem band_crest_eq_logend {R : Rows} {a : O} {u : Tag} {w : List Tag}
    {n : ℕ} (W : ω≤wordValue (u::w)) (Desc : descendingWord (u::w)) :
    bandWordCrest n R a (u::w)=bandCrest n R a (wordValue (u::w))+lhVal (logend (wordValue (u::w))) := by
  rw [bandWordCrest,bandPoint,logend_wordValue_eq_lastRank Desc,bandCrest,bandGrid,bandExp,modeExp,if_neg W.not_gt]

theorem band_infinite_marker {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {δ : O} (W : ω≤δ) (D : δ<A) : Nonempty (BandMarker n R δ) := by
  obtain ⟨u,w,UP,rfl,Desc,Rank,Seeds⟩ := canonical_marked_word hR W D
  have N := List.cons_ne_nil u w
  refine ⟨⟨BandReadMark n R (u::w),?_,band_read_mark_support N,?_,?_,?_⟩⟩
  · rintro x p t ⟨s,C,F⟩
    obtain ⟨SP,PT,RP⟩ := mark_read_gives_grid N F
    obtain ⟨d,DS,G⟩ := chain_start C
    obtain ⟨y,z,q,e,r,H,DE,ES,_⟩ := G
    exact ⟨(chain_rows C).1.trans SP,PT,RP,y,z,q,e,H,
      (DE.trans ES).le.trans (DS.trans (SP.le.trans PT))⟩
  · rintro a r ⟨B,AH,E,Q⟩ L _
    obtain ⟨s,C,F⟩ := band_actual_read_mark hR AH E UP B Q Seeds
    rw [bandCrest,bandGrid,bandExp,modeExp,if_neg W.not_gt]
    refine ⟨s,C,mark_read_end_mono F ?_⟩
    rw [band_crest_eq_logend W Desc,bandCrest,bandGrid,bandExp,modeExp,if_neg W.not_gt]
    exact (add_le_add_iff_left _).2 L
  · intro a ξ p t B AH E Cut Q U J
    exact band_read_mark_lower hR W Desc Rank B AH E Cut Q U J
  · rintro a ⟨B,AH,E,Q⟩
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have L := (lhVal_lt_kappaVal_of_lt hR ((Wilken2021.logend_le_self _).trans_lt B) AA).trans_eq K
    obtain ⟨c,C⟩ := word_split_last (u:=u) (w:=w)
    have V := (band_mixed_point_bar_and_reach hR AH E W B C.symm.le Q).1
    rw [←C] at V
    have U := ((mem_compI_iff_exists_blockJBar hR (admissible_epsilon E).1 AA
      (admissible_epsilon E).2).2 ⟨_,Q,V⟩).2
    change bandWordCrest n R a (u::w)≤lhVal a at U
    rw [band_crest_eq_logend W Desc] at U
    exact ⟨L,U⟩

theorem all_band_markers {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {δ : O} (D : δ<A) : Nonempty (BandMarker n R δ) := by
  rcases lt_or_ge δ ω with W|W
  · obtain ⟨m,rfl⟩ := lt_omega0.1 W
    exact ⟨band_finite_marker hR n m⟩
  · exact band_infinite_marker hR n W D

#print axioms band_read_mark_lower
#print axioms band_infinite_marker
#print axioms all_band_markers
end
end LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
