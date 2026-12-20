import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartSuccessor

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRecurrence
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeMixedRoomNormalize
open RnCanonicalValueLimit
open DotWilkenBridgeUniformRestartSuccessor DotWilkenBridgeUniformRestartCore
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 5500000

theorem mixed_room_mono {R : Rows} {a δ x y : O} (Y : MixedRoom R a δ y) (XY : x≤y) :
    MixedRoom R a δ x := ⟨XY.trans_lt Y.1,((add_le_add_iff_left _).2 XY).trans Y.2⟩

theorem mixed_room_successor_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (W : ω≤δ) (M : MixedHost R δ a) (Room : MixedRoom R a δ r)
    (Donors : ∀ z<a,∃ b,z<b ∧ b<a ∧ MixedHost R δ b ∧ MixedRoom R b δ r) :
    MixedRoom R a δ (r+1) := by
  obtain ⟨D,AH,E,S⟩ := M
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let d := mixedGrid R a δ+r
  have DC : d+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (Room.2.trans_lt (lhVal_lt_coreBound AA))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AV : a≤d+1 := K.symm.trans_le ((nuVal_mem_nuSet hR a1 AA ai S).1.1.trans
    (le_self_add.trans (le_self_add.trans (lt_add_one d).le)))
  have Supply (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
      mixedIndex b δ≤muVal R b ∧ MixedRoom R b δ r := by
    obtain ⟨b,Bz,Ba,⟨BD,BH,B,Bs⟩,RB⟩ := Donors z Z
    exact ⟨b,Bz,Ba,B,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH B,Bs,RB⟩
  have L := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR AA E K AV DC
    (fun F FB=>by
      obtain ⟨b,B,f,C,Top⟩ := mixed_room_diagram_copy hR D W AA E K S Room Supply F
        (fun y J=>⟨(FB y J).1,Order.lt_add_one_iff.1 (FB y J).2⟩)
      exact ⟨f,C.toCovering,fun y J=>(Top y J).2.trans_lt
        ((lhVal_lt_kappaVal_of_lt hR B AA).trans_eq K)⟩)
  have R1 : R 1 (kappaVal R a) (d+1) := by rw [K]; exact L
  exact ⟨(NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt Room.1,
    by simpa only [d,add_assoc] using (kappaVal_spec hR AA).2.1.2 R1⟩

theorem mixed_room_successor_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (W : ω≤δ) (M : MixedHost R δ a)
    (RC : r∈canonicalRange 2) (Floor : lhVal (logend δ)≤r) (Room : MixedRoom R a δ (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ MixedHost R δ b ∧ MixedRoom R b δ r := by
  intro z Z
  obtain ⟨D,AH,E,S⟩ := M
  let c := max δ (max z r)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have ca : c<a := max_lt D (max_lt Z ((lt_add_one r).trans Room.1))
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans AA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  obtain ⟨u,w,UP,Value,Desc,Rank,Seeds⟩ := canonical_marked_word hR W (D.trans AA)
  have Last := (logend_word_value Desc).symm.trans (congrArg logend Value)
  have RR := mixed_room_mono Room (lt_add_one r).le
  have J := actual_mark_room_packet hR AH E UP (Value.trans_lt D) (by rwa [Value])
    Seeds (by rwa [Last]) (by rwa [Value]) Y V
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) VB
  rw [Value] at J
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  obtain ⟨t,TA,x,X,P⟩ := reflect_mark_room_packet hR (List.cons_ne_nil _ _) Reach
    (((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le Room.2) J
  have CD : wordValue (u::w)≤c := Value.trans_le (le_max_left _ _)
  obtain ⟨b,BT,CB,BH,BE,Bm,BR⟩ := mark_room_packet_normalizes hR (W.trans_eq Value.symm) Desc Rank CD
    ((le_max_right z r).trans (le_max_right δ _)) c1A (TA.trans_le AH) X P YR VR
  rw [Value] at Bm BR
  exact ⟨b,((le_max_left z r).trans (le_max_right δ _)).trans_lt CB,BT.trans TA,
    ⟨(le_max_left δ _).trans_lt CB,BH,BE,Bm⟩,BR⟩

theorem mixed_host_overshoot_iff_all_room {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (W : ω≤δ) (M : MixedHost R δ a) :
    mixedIndex a δ<muVal R a ↔ ∀ r<a,MixedRoom R a δ r := by
  obtain ⟨D,AH,E,S⟩ := M
  refine ⟨fun Q _ H=>higher_mixed_has_all_room hR AH E D W Q H,?_⟩
  intro C
  rcases S.lt_or_eq with Q|Q
  · exact Q
  · have L := mixed_wall_before_next_cell hR AH E D W Q.symm
    have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
    rw [(isNormal_add_right (mixedGrid R a δ)).apply_of_isSuccLimit Lim] at L
    exact (L.not_ge (Ordinal.iSup_le fun r=>(C r.1 r.2).2)).elim

theorem mixed_room_at_kappa_iff_wall {R : Rows} (hR : presents (·≤2) false R)
    {a δ x : O} (W : ω≤δ) (Base : MixedHost R δ a) (X : x<a) :
    MixedRoom R a δ (kappaVal R x) ↔ MixedRoom R a δ (lhVal x) := by
  obtain ⟨D,AH,E,Q⟩ := Base
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Xr := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have KP := kappaVal_le_lhVal hR (X.trans AA)
  refine ⟨?_,fun W=>mixed_room_mono W KP⟩
  intro M
  rcases eq_zero_or_pos x with rfl|X0
  · simpa only [lhVal_zero,kappaVal_zero hR] using M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let p := mixedGrid R a δ
  let v := nuVal R a (mixedIndex a δ)
  have DV : kappaVal R a∣v := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Pd : a∣p := dvd_add (show a∣v from K ▸ DV)
    (dvd_mul_right a (cutExp a δ))
  obtain ⟨j,J⟩ := Pd
  have PR : R 1 (p+kappaVal R x) (p+lhVal x) := by
    rw [J,←show kappaVal R a*j=a*j from congrArg (·*j) K]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (X0.trans_le (le_kappaVal hR (X.trans AA))) KP (Xr.le.trans_eq K.symm)).1.2
      (kappaVal_spec hR (X.trans AA)).2.1.1
  have Root := (kappaVal_spec hR AA).2.1.1
  have LB : kappaVal R a≤p+kappaVal R x := (nuVal_mem_nuSet hR a1 AA ai Q).1.1.trans
    (le_self_add.trans le_self_add)
  exact ⟨Xr,(kappaVal_spec hR AA).2.1.2 ((laws hR).trans ((laws hR).between Root LB M.2) PR)⟩

#print axioms mixed_room_successor_of_cofinal
#print axioms mixed_room_successor_reflects
#print axioms mixed_host_overshoot_iff_all_room
#print axioms mixed_room_at_kappa_iff_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRecurrence
