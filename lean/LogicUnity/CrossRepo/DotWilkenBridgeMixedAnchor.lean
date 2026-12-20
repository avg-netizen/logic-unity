import LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchorSupport
import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchor
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeMixedCapWord
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomOrder DotWilkenBridgeMixedRoomRank
open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomDemand DotWilkenBridgeMixedRoomNormalize
open DotWilkenBridgeMixedAnchorSupport
open DotWilkenBridgeLimitWeakPhaseAnchor
open DotWilkenBridgeStackedRoofSyntax (Head)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 5400000

theorem mixed_phase_guard_and_room_for_anchor {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (W : ω≤δ) (Host : MixedHost R δ a) (M : muVal R a=mixedIndex a δ) :
    ∃ z<a,∃ r<a,r∈canonicalRange 2 ∧ lhVal (logend δ)≤r ∧ MixedRoom R a δ r ∧
      ∀ b,z<b → b<a → MixedHost R δ b → MixedRoom R b δ r → False := by
  obtain ⟨D,AH,E,Q⟩ := Host
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨j,_,⟨e⟩⟩ := exists_mixed_cycle_order R δ a
  let t : MixedCycleUpTo R δ a := ⟨a,le_rfl,⟨D,AH,E,Q⟩⟩
  let i := (e t).1
  have IA : i<a := (mixed_cycle_position_le_base t).lt_of_ne
    (fun Eq=>M.not_gt ((mixed_cycle_overshoot_iff_position_eq_base hR W e t).2 Eq))
  have Rbase := mixed_room_baseline hR W t.2.2
  have BA : logend δ<a := (Wilken2021.logend_le_self δ).trans_lt D
  rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨k,J⟩|Lim
  · refine ⟨0,(one_lt_of_eps E).pos,lhVal (logend δ),Rbase.1,lhVal_mem (BA.trans AA),le_rfl,Rbase,?_⟩
    intro b _ BA H _
    let x : MixedCycleUpTo R δ a := ⟨b,BA.le,H⟩
    have L : (e x).1 < i := e.strictMono (show x<t from BA)
    exact (not_lt_zero (L.trans_eq Z)).elim
  · have Ki := (Order.lt_succ k).trans_eq J
    let k' : Set.Iio j := ⟨k,Ki.trans (e t).2⟩
    let q := e.symm k'
    have qT : q<t := (e.symm.strictMono (show k'<e t from Ki)).trans_eq (e.symm_apply_apply t)
    refine ⟨q.1,qT,lhVal (logend δ),Rbase.1,lhVal_mem (BA.trans AA),le_rfl,Rbase,?_⟩
    intro b QB BA H _
    let x : MixedCycleUpTo R δ a := ⟨b,BA.le,H⟩
    have L : (e x).1 < i := e.strictMono (show x<t from BA)
    have C := e.strictMono (show q<x from QB)
    change (e q).1 < (e x).1 at C
    rw [e.apply_symm_apply] at C
    exact L.not_ge (J.symm.trans_le (Order.succ_le_of_lt C))
  · obtain ⟨p,PI,η,EP,Align,Eq,_⟩ := limit_index_aligned_last_power Lim
    have Eta : η<a := ((Ordinal.right_le_opow η one_lt_omega0).trans
      (show (ω:O)^η ≤ i by rw [Eq]; exact le_add_self)).trans_lt IA
    have EA := mixed_shift_index_lt_base E D Eta
    have BaseRank : lhVal (logend δ)≤lhVal (logend δ+η) :=
      (lhVal_strictMono (lt_add_of_pos_right _ EP) (EA.trans AA)).le
    have Div : (ω:O)^η∣i := Eq.symm ▸ dvd_add Align (dvd_refl _)
    have Rk := (mixed_cycle_room_iff_position_divisibility hR W e η t Eta).2 (.inr ⟨Lim.pos,Div⟩)
    have C := (mixed_room_at_kappa_iff_wall hR W t.2.2 EA).1 Rk
    let k' : Set.Iio j := ⟨p,PI.trans (e t).2⟩
    let q := e.symm k'
    have qT : q<t := (e.symm.strictMono (show k'<e t from PI)).trans_eq (e.symm_apply_apply t)
    refine ⟨q.1,qT,lhVal (logend δ+η),C.1,lhVal_mem (EA.trans AA),BaseRank,C,?_⟩
    intro b QB BA H Room
    let x : MixedCycleUpTo R δ a := ⟨b,BA.le,H⟩
    have L : (e x).1 < i := e.strictMono (show x<t from BA)
    have C := e.strictMono (show q<x from QB)
    change (e q).1 < (e x).1 at C
    rw [e.apply_symm_apply] at C
    have BE : η<b := (le_add_self : η≤logend δ+η).trans
      (le_kappaVal hR (EA.trans AA)) |>.trans ((kappaVal_le_lhVal hR (EA.trans AA))) |>.trans_lt Room.1
    have Bk := mixed_room_mono Room (kappaVal_le_lhVal hR (EA.trans AA))
    have Pass := (mixed_cycle_room_iff_position_divisibility hR W e η x BE).1 Bk
    have HD := (Pass.resolve_left EP.ne').2
    exact L.not_ge (Eq.trans_le (aligned_room_next_index (opow_pos η omega0_pos) Align HD C))

theorem build_mixed_phase_anchor_seed {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a<nativeChainIndex 1) (E : IsEps a)
    (D : δ<a) (W : ω≤δ) (MU : muVal R a=mixedIndex a δ)
    {ι : Type} {F : ι→O} (FL : ∀ i,F i<a) (Cof : ∀ b<a,∃ i,b<F i)
    (Seeds : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  let H : MixedHost R δ a := ⟨D,AH.le,E,MU.ge⟩
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨z,ZA,r,RA,RC,RB,Room,NoEarly⟩ := mixed_phase_guard_and_room_for_anchor hR W H MU
  let c := max δ (max z r)
  have ca : c<a := max_lt D (max_lt ZA RA)
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans AA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨Z,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  obtain ⟨u,w,UP,Value,Desc,Rank,WT⟩ := canonical_marked_word hR W (D.trans AA)
  have Last := (DotWilkenBridgeMixedCapAll.logend_word_value Desc).symm.trans (congrArg logend Value)
  obtain ⟨v,VP,Packet⟩ := actual_mark_room_packet hR AH.le E UP (Value.trans_lt D) (by rw [Value]; exact MU.ge)
    WT (by rwa [Last]) (by rwa [Value]) Y Z
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB
  obtain ⟨P,XP,TP,PV,Exact,Bare⟩ := sampled_room_roof hR (List.cons_ne_nil _ _) Packet
  have CD : wordValue (u::w)≤c := Value.trans_le (le_max_left _ _)
  have CR : r≤c := (le_max_right z r).trans (le_max_right δ _)
  have Loft (u' e : O) (EH : e<nativeChainIndex 1) (X : Head P R u' e) :
      ∃ b<e,a≤b ∧ ∃ x y,u'<x ∧ y<e ∧ R 2 x y ∧ DotWilkenBridgeStackedRoofGeometry.Cell R x y b := by
    obtain ⟨x,X,PX⟩ := X
    obtain ⟨b,BE,CB,BH,B,BQ,BR,Cell⟩ := mark_room_packet_normalizes_with_cell hR
      (W.trans_eq Value.symm) Desc Rank CD CR c1A EH X (Exact x e PX) YR ZR
    rw [Value] at BQ BR
    have Ge : a≤b := le_of_not_gt fun BA=>NoEarly b
      (((le_max_left z r).trans (le_max_right δ _)).trans_lt CB) BA
      ⟨(le_max_left δ _).trans_lt CB,BH,B,BQ⟩ BR
    exact ⟨b,BE,Ge,Cell⟩
  exact anchor_seed_from_layer_loft hR AH E XP TP
    Bare Loft FL Cof Seeds
    ⟨_,by simpa only [Value] using Room.2,v,VP,PV⟩

#print axioms mixed_phase_guard_and_room_for_anchor
#print axioms build_mixed_phase_anchor_seed
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedAnchor
