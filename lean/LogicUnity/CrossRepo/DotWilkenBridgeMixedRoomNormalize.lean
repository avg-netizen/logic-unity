import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomDemand

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomNormalize
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapDivisibility DotWilkenBridgeMixedCapWord
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapPacket DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

theorem mark_at_native_terminal_grid {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ p : O} (AH : b≤nativeChainIndex 1) (E : IsEps b) (D : Δ<b) (W : ω≤Δ)
    (M : muVal R b=mixedIndex b Δ) (Q : ξ≤muVal R b)
    (LOW : nuVal R b ξ+cutGrid b Δ≤p) (P : R 2 (nuVal R b ξ) p) :
    ξ=mixedIndex b Δ ∧ p=mixedGrid R b Δ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 P
  have Xi : ξ=mixedIndex b Δ := (Q.trans_eq M).eq_of_not_lt fun H=>by
    have U := earlier_mixed_bar_width_le hR AA E W D M.ge H
    have P0 := PP.1
    unfold blockJBar at P0
    rw [if_pos (H.trans_eq M.symm),←nuWidth_endpoint hR AA E (H.trans_eq M.symm)] at P0
    have V := (add_le_add_iff_left (nuVal R b ξ)).2 U
    rw [K] at V
    exact (P0.2.trans_le V).not_ge LOW
  obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
    (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
  have Pe : p≤lhVal b := ((mem_compI_iff_exists_blockJBar hR b1 AA bi).2 ⟨ξ,Q,PP.1⟩).2
  have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun x : O=>nuVal R b ξ+x*j) K)
  have Lower : cutExp b Δ≤j := (mul_le_mul_iff_right₀ b1.pos).1 ((add_le_add_iff_left _).1 (LOW.trans_eq Jb))
  have A : p<mixedGrid R b Δ+b := Pe.trans_lt (mixed_wall_before_next_cell hR AH E D W M)
  have B : j<cutExp b Δ+1 := by
    apply (mul_lt_mul_iff_right₀ b1.pos).1
    apply (add_lt_add_iff_left (nuVal R b (mixedIndex b Δ))).1
    rw [mul_add_one,←add_assoc,←show cutGrid b Δ=b*cutExp b Δ from rfl]
    rwa [Jb,Xi] at A
  have I := Lower.antisymm (lt_add_one_iff.1 B)
  refine ⟨Xi,?_⟩
  change p=nuVal R b (mixedIndex b Δ)+b*cutExp b Δ
  rw [Jb,Xi,←I]

theorem mark_room_packet_normalizes_with_cell {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (W : ω≤wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {guard u x t r : O} {Y Z : Finset O} (Guard : wordValue w≤guard) (Gr : r≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : u<x) (H : MarkRoomPacket R w Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ mixedIndex b (wordValue w)≤muVal R b ∧
      MixedRoom R b (wordValue w) r ∧ (∃ p q,u<p ∧ q<t ∧ R 2 p q ∧ Cell R p q b) := by
  obtain ⟨y,z,s,d,p,F,Read,RT,⟨f,FY,BY⟩,g,G,GB⟩ := H
  have NE : w≠[] := by
    intro L
    rw [L,wordValue] at W
    exact omega0_pos.not_ge W
  have DT := word_read_start_le (mark_read_to_word Read)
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
  have XD := (F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le
  have XT := XD.trans DT
  have XP := XD.trans (mark_read_gives_grid NE Read).1.le
  have PT := (mark_read_gives_grid NE Read).2.1
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-k≤t-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard<b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  have DA := Guard.trans_lt Gbound
  obtain ⟨U,_,_,_,_,Bounds,Map⟩ := mark_read_support XD Read
  have Read' : MarkRead R v (p-k) w (d-k) (t-k) := by
    rw [show v=x-k from N.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  have Lower := fan_top_grid_lower hR AA E N.admitted N.fan
  have Base : v+b*(b*ω+0)≤d-k := by
    apply le_trans _ Lower
    rw [K,add_zero,phaseExp,Nat.cast_zero,add_zero]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (le_self_add.trans le_self_add) b)
  have Exps (u) (U : u∈w) : u.1<b :=
    ((Ordinal.right_le_opow u.1 one_lt_omega0).trans (tag_pow_le_word_value U)).trans_lt DA
  have M : mixedIndex b (wordValue w)≤muVal R b := by
    by_contra! Small
    have Z := low_cap_word_bounds hR BH E W DA Cut Small N.admitted N.endpoint NE Desc Rank Exps (c:=0) (fun _ _=>dvd_zero _) Base (mark_read_to_word Read')
    rw [zero_add] at Z
    exact (lt_irrefl _ Z)
  refine ⟨b,N.base_lt,Gbound,BH,E,M,?_,N.cell⟩
  rcases M.lt_or_eq with High|Exact
  · exact higher_mixed_has_all_room hR BH E DA W High (Gr.trans_lt Gbound)
  · have P := marked_read_lower_grid hR BH E W DA Cut Exact.ge N.admitted N.endpoint
      NE Desc Rank Exps (c:=0) (fun _ _=>dvd_zero _) Base Read'
    rw [zero_add] at P
    have P0 := mark_read_gives_grid NE Read'
    obtain ⟨_,G0⟩ := mark_at_native_terminal_grid hR BH E DA W Exact.symm N.admitted P P0.2.2
    have DD := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 P0.2.2).2
    have FX := seed_map_through_local_chart L FY (fun u U=>⟨XP.trans (BY u U).1.le,(BY u U).2⟩)
    have FB (u) (U : u∈Y) : p-k<f u-k ∧ f u-k≤t-k := by
      exact ⟨(L p (f u) XP PT (XP.trans (BY u U).1.le) (BY u U).2).1.2 (BY u U).1,
        L.le (XP.trans (BY u U).1.le) (BY u U).2 le_rfl⟩
    have Cap : (t-k)-(p-k)<b := (add_lt_add_iff_left (p-k)).1
      ((Ordinal.add_sub_cancel_of_le P0.2.1).trans_lt
        (N.endpoint.trans_lt ((mixed_wall_before_next_cell hR BH E DA W Exact.symm).trans_eq
          (congrArg (·+b) G0.symm))))
    have R := seeded_rank_read_inside_any_grid_cell hR AA E K DD P0.2.1 Cap FX FB RankY
    refine ⟨R.trans_lt Cap,?_⟩
    rw [←G0]
    exact (((add_le_add_iff_left _).2 R).trans_eq (Ordinal.add_sub_cancel_of_le P0.2.1)).trans N.endpoint

theorem mark_room_packet_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (W : ω≤wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {guard x t r : O} {Y Z : Finset O} (Guard : wordValue w≤guard) (Gr : r≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : 0<x) (H : MarkRoomPacket R w Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ mixedIndex b (wordValue w)≤muVal R b ∧
      MixedRoom R b (wordValue w) r := by
  obtain ⟨b,BT,GB,BH,E,Q,Room,_⟩ := mark_room_packet_normalizes_with_cell hR W Desc Rank Guard Gr GA TH X H RankY RankZ
  exact ⟨b,BT,GB,BH,E,Q,Room⟩

#print axioms mark_at_native_terminal_grid
#print axioms mark_room_packet_normalizes_with_cell
#print axioms mark_room_packet_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomNormalize
