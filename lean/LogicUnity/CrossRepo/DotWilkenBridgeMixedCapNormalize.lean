import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapWord

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapDivisibility DotWilkenBridgeMixedCapWord
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 3500000

theorem low_cap_word_bounds {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ e : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (W : ω≤Δ) (B : Δ<b) (Cut : phaseIndex b 0≤muVal R b)
    (Small : muVal R b<mixedIndex b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(b*ω+c)≤s) (Read : WordRead R (nuVal R b ξ) w s e) :
    c+wordValue w<Δ := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,GB⟩,Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have JL := grid_coefficient_bounds_for_small_mixed_mu hR AA E W B Cut Small Q PP.1 J
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : b*ω+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : b*ω≤b*ω+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d<Δ := (add_lt_add_iff_left _).1 (D.symm.trans_lt JL)
    have Ud : u∈u::w := List.mem_cons_self
    have Div := grid_rank_seed_forces_local_divisor hR BH E (Exps u Ud) (zero_le.trans_lt CD)
      (DL.trans B) D Q PT (TE.trans EW) RT J RP G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(b*ω+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(b*ω+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change c+((ω:O)^u.1+wordValue w)<Δ
    rw [←add_assoc]
    by_cases L : w=[]
    · simpa only [L,wordValue,add_zero] using Next.trans_lt DL
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))

theorem mixed_word_packet_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (W : ω≤wordValue w) (Desc : descendingWord w) (Rank : rankWord R w)
    {guard x t : O} {Z : Finset O} (Guard : wordValue w≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : 0<x) (H : WordPacket R w Z x t)
    (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ mixedIndex b (wordValue w)≤muVal R b := by
  obtain ⟨y,z,s,d,F,Read,RT,g,G,GB⟩ := H
  have DT := word_read_start_le Read
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F) DT RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  obtain ⟨BH,E,Cut⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have XD := (F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))).le
  have XT := XD.trans DT
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-k≤t-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard<b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  refine ⟨b,N.base_lt,Gbound,BH,E,le_of_not_gt ?_⟩
  intro Small
  obtain ⟨Y,_,_,_,Bounds,Map⟩ := word_read_support XD Read
  have Read' : WordRead R v w (d-k) (t-k) := by
    rw [show v=x-k from N.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  have D := Guard.trans_lt Gbound
  have Lower := fan_top_grid_lower hR AA E N.admitted N.fan
  have Base : v+b*(b*ω+0)≤d-k := by
    apply le_trans _ Lower
    rw [K,add_zero,phaseExp,Nat.cast_zero,add_zero]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (le_self_add.trans le_self_add) b)
  have Nonempty : w≠[] := by
    intro L
    rw [L,wordValue] at W
    exact omega0_pos.not_ge W
  have Exps (u) (U : u∈w) : u.1<b :=
    ((Ordinal.right_le_opow u.1 one_lt_omega0).trans (tag_pow_le_word_value U)).trans_lt D
  exact (lt_irrefl (wordValue w))
    (by simpa only [zero_add] using low_cap_word_bounds hR BH E W D Cut Small N.admitted N.endpoint Nonempty Desc Rank Exps (c:=0) (fun _ _=>dvd_zero _) Base Read')

#print axioms low_cap_word_bounds
#print axioms mixed_word_packet_normalizes
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
