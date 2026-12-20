import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDemands
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCopy
import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictGrid

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomRecurrence
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomCopy DotWilkenBridgeStrictRoomDemands
open DotWilkenBridgeLimitStrictGrid DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeWideTailGeometry DotWilkenBridgeWideRestartSeed
open DotWilkenBridgePacketDescent (LocalIso no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open RnCarlsonIncompressible
open RnSerialCalibration (rows2_rows1)
open RnCanonicalValueLimit
open RnKappaIndex (laws)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2400000

theorem seed_map_through_local_chart {R : Rows} {Y : Finset O} {x e : O} {f g : O→O}
    (L : LocalIso R x e g) (F : SeedMap R Y f) (B : ∀ p∈Y,x≤f p ∧ f p≤e) :
    SeedMap R Y (g∘f) := by
  have Iso (p) (P : p∈Y) (q) (Q : q∈Y) := L (f p) (f q) (B p P).1 (B p P).2 (B q Q).1 (B q Q).2
  exact ⟨fun p P q Q L=>(Iso p P q Q).1.2 (F.1 p P q Q L),
    fun p P q Q L R1=>(Iso p P q Q).2.1.2 (F.2.1 p P q Q L R1),
    fun p P q Q L R2=>(Iso p P q Q).2.2.2 (F.2.2 p P q Q L R2)⟩

theorem restart_seed_rank_reads_residual {R : Rows} (hR : presents (·≤2) false R)
    {b t r : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (M : muVal R b=restartIndex b) (tL : t≤lhVal b)
    {Y : Finset O} {f : O→O} (F : SeedMap R Y f)
    (B : ∀ p∈Y,restartCrest R b<f p ∧ f p≤t)
    (Rank : ∀ g : O→O, SeedMap R Y g → (∀ p∈Y,0<g p) →
      ∀ x : O,(∀ p∈Y,g p≤x) → r≤x)
    (W : restartCrest R b≤t) : RestartRoom R b r := by
  let w := restartCrest R b
  have aA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have Hit := exact_restart_wall_before_next_cell hR BH E M
  have cap : t-w<b := by
    exact (add_lt_add_iff_left w).1 ((Ordinal.add_sub_cancel_of_le W).trans_lt (tL.trans_lt Hit))
  have Wd : kappaVal R b∣w := dvd_add (nuVal_mem_nuSet hR b1 aA bi M.ge).2.1
    (K.symm ▸ dvd_mul_right b (b*ω+2))
  obtain ⟨j,J⟩ := Wd
  let g (p : O) := f p-w
  have gE (p) (P : p∈Y) : w+g p=f p := Ordinal.add_sub_cancel_of_le (B p P).1.le
  have gL (p) (P : p∈Y) : g p≤t-w := (add_le_add_iff_left w).1
     ((gE p P).trans_le ((B p P).2.trans_eq (Ordinal.add_sub_cancel_of_le W).symm))
  have gp (p) (P : p∈Y) : 0<g p := (add_lt_add_iff_left w).1 (by rw [add_zero,gE p P]; exact (B p P).1)
  have gl (p) (P : p∈Y) (q) (Q : q∈Y) (L : p<q) : g p<g q :=
    (add_lt_add_iff_left w).1 ((gE p P).trans_lt ((F.1 p P q Q L).trans_eq (gE q Q).symm))
  have GG : SeedMap R Y g := by
    refine ⟨gl,?_,?_⟩
    · intro p P q Q L U
      have T := F.2.1 p P q Q L U
      rw [←gE p P,←gE q Q,J] at T
      exact (smallInterval_recurrence hR b1 aA bi j _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt cap).le.trans_eq K.symm)).1.1 T
    · intro p P q Q L U
      have T := F.2.2 p P q Q L U
      rw [←gE p P,←gE q Q,J] at T
      exact (smallInterval_recurrence hR b1 aA bi j _ _ (gp p P) (gl p P q Q L).le
        (((gL q Q).trans_lt cap).le.trans_eq K.symm)).2.1 T
  have L := Rank g GG gp _ gL
  exact ⟨L.trans_lt cap,(((add_le_add_iff_left w).2 L).trans_eq (Ordinal.add_sub_cancel_of_le W)).trans tL⟩

theorem restart_demands_normalize_to_earlier_room {R : Rows} (hR : presents (·≤2) false R)
    {a e c r : O} (AH : a≤nativeChainIndex 1) (EA : e<a)
    {Y Z : Finset O} (P : RestartDemands R Y Z e)
    (RankY : ∀ g : O→O, SeedMap R Y g → (∀ p∈Y,0<g p) →
      ∀ x : O,(∀ p∈Y,g p≤x) → r≤x)
    (RankZ : ∀ g : O→O, SeedMap R Z g → (∀ p∈Z,0<g p) →
      ∀ x : O,(∀ p∈Z,g p≤x) → lhVal (c+1)≤x)
    (CA : c+1<A) (RC : r≤c) :
    ∃ b,c<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b r := by
  obtain ⟨x,y,z,s,d,⟨xy,yz,zs,sd,Ry,Rz,Rd,RS⟩,de,R1,f,F,Gx,g,G,Gy⟩ := P
  have Xe : x≤e := (xy.trans (yz.trans (zs.trans (sd.trans_le de)))).le
  have Xd : x≤d := (xy.trans (yz.trans (zs.trans sd))).le
  have EH := EA.trans_le AH
  have T : WeakRoof R x y z s e := ⟨⟨xy,yz,zs,Ry,Rz,RS⟩,sd.le.trans de,R1⟩
  obtain ⟨b,BH,E,k,K,L,C,D,EE,EW⟩ := normalize_weak_roof_below_three_chain hR e EH T
  have bA := BH.trans (nativeChainIndex_lt_A 1)
  have TL := weakRoof_map (f:=fun t : O=>t-k) T L
  have de' := L.le Xd de le_rfl
  have sd' := (L s d (xy.trans (yz.trans zs)).le (sd.le.trans de) Xd de).1.2 sd
  have R2d := (L x d le_rfl Xe Xd de).2.2.2 Rd
  have R1d := (L x d le_rfl Xe Xd de).2.1.2 (rows2_rows1 hR Rd)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  obtain ⟨q,Q,Bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 bA bi).1 C
  have Rq := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).2 ⟨Bar,D⟩
  have Xq : nuVal R b q=x-k := (in_bar_lower Bar).antisymm (le_of_not_gt fun J=>
    no_proper_three_chain_below_native_first_host hR
      (((TL.1.2.1.trans (TL.1.2.2.1.trans_le TL.2.1)).trans_le EE).trans EH)
      J TL.1.1 Rq TL.1.2.2.2.1)
  obtain ⟨⟨X,Y0,Z0,A0,B0,RR⟩,_,_⟩ := TL
  have Pent : BeyondCyclePat R (nuVal R b q) (y-k) (z-k) (s-k) (d-k) :=
    Xq.symm ▸ ⟨X,Y0,Z0,sd',A0,B0,R2d,RR⟩
  have Strict := grid_pentagon_forces_strict_cycle hR bA E Q ⟨_,_,_,Pent,
    (show R 1 (nuVal R b q) (d-k) by rw [Xq]; exact R1d)⟩
  have xb : x-k<e := (X.trans (Y0.trans (Z0.trans sd'))).trans_le (de'.trans EE)
  have BL : b<a := ((le_kappaVal hR bA).trans C.1).trans_lt (xb.trans EA)
  have FG := seed_map_through_local_chart L G (fun p P=>⟨(Gy p P).1.le,(Gy p P).2⟩)
  have gp (p) (P : p∈Z) : 0<g p-k := zero_le.trans_lt
    ((L x (g p) le_rfl Xe (Gy p P).1.le (Gy p P).2).1.2 (Gy p P).1)
  have GD (p) (P : p∈Z) : g p-k≤e-k := L.le (Gy p P).1.le (Gy p P).2 le_rfl
  have D0 := RankZ _ FG gp _ GD
  have CB : c<b := by
    by_contra! N
    exact (lhVal_strictMono (N.trans_lt (lt_add_one c)) CA).not_ge (D0.trans EW)
  refine ⟨b,CB,BL,E,Strict,?_⟩
  rcases (restart_index_admitted hR bA E Strict).lt_or_eq with M|M
  · exact overshoot_has_all_restart_room hR BH.le E M (RC.trans_lt CB)
  · have EL : q=restartIndex b := (Q.eq_of_not_lt fun lt=>no_pentagon_in_bar_below_strict_successor
      hR bA E M.symm lt Pent
      ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).1 Pent.2.2.2.2.2.2.1).1
      ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).1 Pent.2.2.2.2.1).2
      ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).1 Pent.2.2.2.2.2.1).2
      ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 bA bi Q).1 Pent.2.2.2.2.2.2.1).2).trans M.symm
    have J (w : O) := (rowTwo_nuVal_iff_mem_bar_dvd (x:=w) hR b1 bA bi Q).1
    have P4 := pentagon_top_ge_local_grid hR Pent bA E Q (J _ Pent.2.2.2.2.2.2.1).1
      (J _ Pent.2.2.2.2.1).2 (J _ Pent.2.2.2.2.2.1).2 (J _ Pent.2.2.2.2.2.2.1).2
    rw [EL,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH.le E] at P4
    have FF := seed_map_through_local_chart L F (fun p P=>⟨Xd.trans (Gx p P).1.le,(Gx p P).2⟩)
    refine restart_seed_rank_reads_residual hR BH.le E M.symm EW FF ?_ RankY (P4.trans de')
    intro p P
    exact ⟨P4.trans_lt ((L d (f p) Xd de (Xd.trans (Gx p P).1.le) (Gx p P).2).1.2 (Gx p P).1),
      L.le (Xd.trans (Gx p P).1.le) (Gx p P).2 le_rfl⟩

theorem restart_room_successor_reflects {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a)
    (RC : r∈canonicalRange 2) (Room : RestartRoom R a (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b r := by
  intro z Z
  let c := max z r
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have ca : c<a := max_lt Z ((lt_add_one r).trans Room.1)
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans aA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 aA).trans_eq K
  obtain ⟨Z,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have RR : RestartRoom R a r := ⟨(lt_add_one r).trans Room.1,
    ((add_le_add_iff_left _).2 (lt_add_one _).le).trans Room.2⟩
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
  rw [K] at Reach
  obtain ⟨t,TA,J⟩ := reflect_restart_demands hR Reach
    (((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le Room.2)
    (strict_room_realizes_restart_demands hR aA E K S RR Y Z
      (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB)
  obtain ⟨b,CB,BA,BE,Bs,BR⟩ := restart_demands_normalize_to_earlier_room hR AH TA J YR ZR c1A (le_max_right _ _)
  exact ⟨b,(le_max_left _ _).trans_lt CB,BA,BE,Bs,BR⟩

theorem restart_room_successor_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a)
    (Room : RestartRoom R a r)
    (Donors : ∀ z<a,∃ b,z<b ∧ b<a ∧ IsEps b ∧ b^ω<muVal R b ∧ RestartRoom R b r) :
    RestartRoom R a (r+1) := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Q := restart_index_admitted hR aA E S
  let d := restartCrest R a+r
  have DC : d+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (Room.2.trans_lt (lhVal_lt_coreBound aA))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have AV : a≤d+1 := K.symm.trans_le ((nuVal_mem_nuSet hR a1 aA ai Q).1.1.trans
    (le_self_add.trans (le_self_add.trans (lt_add_one d).le)))
  have Supply (z : O) (Z : z<a) : ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
      restartIndex b≤muVal R b ∧ RestartRoom R b r := by
    obtain ⟨b,Bz,Ba,B,Bs,RB⟩ := Donors z Z
    exact ⟨b,Bz,Ba,B,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (Ba.le.trans AH) B,restart_index_admitted hR (Ba.trans aA) B Bs,RB⟩
  have L := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K AV DC
    (fun F FB=>by
      obtain ⟨b,B,f,C,Top⟩ := restart_room_diagram_copy hR aA E K Q Room Supply F
        (fun y J=>⟨(FB y J).1,Order.lt_add_one_iff.1 (FB y J).2⟩)
      exact ⟨f,C.toCovering,fun y J=>(Top y J).2.trans_lt
        ((lhVal_lt_kappaVal_of_lt hR B aA).trans_eq K)⟩)
  have R1 : R 1 (kappaVal R a) (d+1) := by rw [K]; exact L
  exact ⟨(NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt Room.1,
    by simpa only [d,add_assoc] using (kappaVal_spec hR aA).2.1.2 R1⟩

#print axioms restart_room_successor_reflects
#print axioms restart_room_successor_of_cofinal
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomRecurrence
