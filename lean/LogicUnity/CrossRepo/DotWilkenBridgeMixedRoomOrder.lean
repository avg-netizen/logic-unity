import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRecurrence
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartOrder

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomOrder
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRecurrence
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder
open RnCanonicalValueLimit
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

theorem mixed_room_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (W : ω≤δ) (M : MixedHost R δ a) : MixedRoom R a δ (lhVal (logend δ)) := by
  obtain ⟨D,AH,E,Q⟩ := M
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨u,w,P,F,DD,Rank,Seeds⟩ := canonical_marked_word hR W (D.trans AA)
  have Last : lastRank (u::w)=logend δ := (logend_word_value DD).symm.trans (congrArg logend F)
  have U := (actual_mixed_packet hR AH E P (F.trans_lt D) (by rwa [F]) Seeds ∅ (by simp)).2.1
  refine ⟨(lhVal_lt_kappaVal_of_lt hR ((Wilken2021.logend_le_self δ).trans_lt D) AA).trans_eq K,?_⟩
  simpa only [mixedCrest,mixedPoint,mixedGrid,F,Last] using U

theorem mixed_wall_index_successor_iff_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a δ x : O} (W : ω≤δ) (M : MixedHost R δ a) (X : x<a) (Base : logend δ≤x) :
    MixedRoom R a δ (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ MixedHost R δ b ∧ MixedRoom R b δ (kappaVal R x) := by
  have AA := M.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit M.2.2.1 (one_lt_of_eps M.2.2.1).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR M.2.1 M.2.2.1
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (logend δ)≤lhVal x := by
    rcases Base.lt_or_eq with F|F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro R z Z
    obtain ⟨b,Bz,Ba,B,Room⟩ := mixed_room_successor_reflects hR W M (lhVal_mem XX) FL R z Z
    exact ⟨b,Bz,Ba,B,mixed_room_mono Room (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z<a) (sr : s≤lhVal x) :
        ∃ b,z<b ∧ b<a ∧ MixedHost R δ b ∧ MixedRoom R b δ s := by
      obtain ⟨b,Z,B,H,T⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T.1
      exact ⟨b,Z,B,H,mixed_room_mono ((mixed_room_at_kappa_iff_wall hR W H XB).1 T) sr⟩
    have Lower (s : O) : s≤lhVal x → MixedRoom R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨c,rfl⟩|Lim
        · exact mixed_room_zero hR M.2.1 M.2.2.1 M.1 W M.2.2.2
        · have U : c≤lhVal x := (Order.lt_succ c).le.trans sr
          simpa only [Order.succ_eq_add_one] using mixed_room_successor_of_cofinal hR W M
            (IH c (Order.lt_succ c) U) (fun z Z=>donors z c Z U)
        · refine ⟨sr.trans_lt LX,?_⟩
          rw [(isNormal_add_right (mixedGrid R a δ)).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
    exact mixed_room_successor_of_cofinal hR W M (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)

theorem mixed_next_iff_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    mixedIndex a (δ+1)≤muVal R a ↔ mixedIndex a δ<muVal R a := by
  have J : mixedIndex a δ<mixedIndex a (δ+1) := (isNormal_opow one_lt_omega0).strictMono
    ((add_lt_add_iff_left (a*ω)).2 (lt_add_one δ))
  refine ⟨J.trans_le,?_⟩
  intro LT
  obtain ⟨e,_,U⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have Z : cutExp a δ<e := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (LT.trans_eq U)
  change (ω:O)^cutExp a (δ+1)≤muVal R a
  rw [cutExp_succ,U]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt Z)

theorem mixed_host_closed {R : Rows} (hR : presents (·≤2) false R) :
    ∀ δ : O, ω≤δ → ∀ {a : O},0<a → a≤nativeChainIndex 1 →
      (∀ z<a,∃ b,z<b ∧ b<a ∧ MixedHost R δ b) → MixedHost R δ a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro W a AP AH C
    obtain ⟨b,_,BA,B⟩ := C 0 AP
    have DA := B.1.trans BA
    have S0 : PhaseCycle R 0 a := phase_cycle_closed hR 0 AP AH (by
      intro z Z
      obtain ⟨b,ZB,BA,H⟩ := C z Z
      have L : phaseExp b 0≤cutExp b δ := by
        simp only [phaseExp,cutExp,Nat.cast_zero,add_zero]
        exact (add_le_add_iff_left _).2 (one_lt_omega0.le.trans W)
      exact ⟨b,ZB,BA,H.2.1,H.2.2.1,((isNormal_opow one_lt_omega0).monotone L).trans H.2.2.2⟩)
    have E := S0.2.1
    refine ⟨DA,AH,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨γ,rfl⟩|Lim
    · exact False.elim (omega0_pos.not_ge (Z ▸ W))
    · have Wγ : ω≤γ := le_of_not_gt (fun L=> W.not_gt (Order.succ_eq_add_one γ ▸ isSuccLimit_omega0.add_one_lt L))
      have C0 : ∀ z<a,∃ b,z<b ∧ b<a ∧ MixedHost R γ b := by
        intro z Z
        obtain ⟨b,ZB,BA,D,BH,BE,Q⟩ := C z Z
        have L := (mixed_next_iff_strict hR BH BE).1 (by rwa [←Order.succ_eq_add_one])
        exact ⟨b,ZB,BA,(Order.lt_succ γ).trans D,BH,BE,L.le⟩
      have M := IH γ (Order.lt_succ γ) Wγ AP AH C0
      rw [Order.succ_eq_add_one]
      apply (mixed_next_iff_strict hR AH E).2
      apply (mixed_host_overshoot_iff_all_room hR Wγ M).2
      intro r
      induction r using Ordinal.lt_wf.induction with
      | h r J =>
        intro RA
        rcases Ordinal.zero_or_succ_or_isSuccLimit r with U|⟨s,rfl⟩|L
        · rw [U]; exact mixed_room_zero hR AH E M.1 Wγ M.2.2.2
        · have SA := (Order.lt_succ s).trans RA
          rw [Order.succ_eq_add_one]
          refine mixed_room_successor_of_cofinal hR Wγ M (J s (Order.lt_succ s) SA) ?_
          intro z Z
          obtain ⟨b,BZ,BA,D,BH,BE,Q⟩ := C (max z s) (max_lt Z SA)
          have VS := (mixed_next_iff_strict hR BH BE).1 (by rwa [←Order.succ_eq_add_one])
          exact ⟨b,(le_max_left z s).trans_lt BZ,BA,⟨(Order.lt_succ γ).trans D,BH,BE,VS.le⟩,
            higher_mixed_has_all_room hR BH BE ((Order.lt_succ γ).trans D) Wγ VS
              ((le_max_right z s).trans_lt BZ)⟩
        · refine ⟨RA,?_⟩
          rw [(isNormal_add_right (mixedGrid R a γ)).apply_of_isSuccLimit L]
          exact Ordinal.iSup_le fun u=>(J u.1 u.2 (u.2.trans RA)).2
    · have N : IsNormal (mixedIndex a) :=
        (isNormal_opow one_lt_omega0).comp (isNormal_add_right (a*ω))
      rw [N.apply_of_isSuccLimit Lim]
      apply Ordinal.iSup_le
      intro u
      rcases lt_or_ge u.1 ω with U|U
      · obtain ⟨n,F⟩ := lt_omega0.1 U
        have LE : mixedIndex a u.1≤phaseIndex a n := by
          rw [mixedIndex,cutExp,phaseIndex,phaseExp,F]
          exact (isNormal_opow one_lt_omega0).monotone (lt_add_one (a*ω+(n:O))).le
        apply LE.trans
        exact (phase_cycle_closed hR n AP AH (fun z Z=>by
          obtain ⟨b,ZB,BA,H⟩ := C z Z
          have L : phaseExp b n≤cutExp b δ := by
            unfold phaseExp cutExp
            rw [add_assoc]
            exact (add_le_add_iff_left _).2
              ((isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 n)).le.trans W)
          exact ⟨b,ZB,BA,H.2.1,H.2.2.1,((isNormal_opow one_lt_omega0).monotone L).trans H.2.2.2⟩)).2.2
      · exact (IH u.1 u.2 U AP AH (fun z Z=>by
          obtain ⟨b,ZB,BA,D,BH,BE,Q⟩ := C z Z
          exact ⟨b,ZB,BA,u.2.trans D,BH,BE,(show mixedIndex b u.1≤mixedIndex b δ from
            (isNormal_opow one_lt_omega0).monotone ((add_le_add_iff_left _).2 u.2.le)).trans Q⟩)).2.2.2

#print axioms mixed_room_baseline
#print axioms mixed_wall_index_successor_iff_cofinal
#print axioms mixed_next_iff_strict
#print axioms mixed_host_closed
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomOrder
