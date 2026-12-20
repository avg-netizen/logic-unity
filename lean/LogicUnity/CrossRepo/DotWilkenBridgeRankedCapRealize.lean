import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapPacket

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeRankedCapPacket
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 3500000

theorem actual_ranked_packet {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (EP : 0 < η) (EA : η < a)
    (Q : rankedIndex a η ≤ muVal R a)
    (Y Z : Finset O) (YB : ∀ y∈Y,0 < y ∧ y ≤ lhVal η) (ZB : ∀ z∈Z,0 < z ∧ z < a) :
    let e := rankedCrest R a η
    (∃ x,0 < x ∧ CapPacket R Y Z x e) ∧ e ≤ lhVal a ∧ (rankedIndex a η < muVal R a→e < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let δ := (ω:O)^η
  let q := rankedIndex a η
  let v := nuVal R a q
  let p := v+cutGrid a δ
  let g := p+kappaVal R η
  let e := p+lhVal η
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0 < v := a1.pos.trans_le (K.symm.trans_le VX.1.1)
  have va : a ≤ v := K.symm.trans_le VX.1.1
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have Rp := EP.trans_le ((le_kappaVal hR (EA.trans AA)).trans (kappaVal_le_lhVal hR (EA.trans AA)))
  have pa : kappaVal R a∣p := dvd_add VX.2.1 (K.symm ▸ dvd_mul_right a (cutExp a δ))
  have Gp : p < g := lt_add_of_pos_right _ (EP.trans_le (le_kappaVal hR (EA.trans AA)))
  have GE : g ≤ e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have PE : p < e := Gp.trans_le GE
  have RK : kappaVal R η < kappaVal R a := kappaVal_strictMono hR EA AA
  obtain ⟨J0,J1,JR⟩ := raw_grid_wall_at_principal_limit E EP EA
  have Ag : g∈blockJBar R a q := by
    rcases Q.lt_or_eq with I|I
    · have W := nuWidth_endpoint hR AA E I
      rw [ranked_nonterminal_width_exact hR AA E EP EA I,K,mul_add_one,←add_assoc] at W
      have Gv : g < nuVal R a (q+1) := ((add_lt_add_iff_left p).2 (RK.trans_eq K)).trans_eq W
      rw [blockJBar,if_pos I]
      exact ⟨le_self_add.trans le_self_add,Gv⟩
    · have LL := (chart_adjunction hR AA E VX.1.2).2
        (show cutGrid a δ+η ≤ lowerChart R a v (lhVal a) from ranked_terminal_relative_lower hR AA E EP EA I.symm)
      rw [cutGrid,lift_mul_add EA,K] at LL
      rw [blockJBar,if_neg I.not_lt]
      exact ⟨le_self_add.trans le_self_add,LL⟩
  have Pg : R 1 p g := by
    have G' : v+kappaVal R a*cutExp a δ+kappaVal R η∈blockJBar R a q := by rw [K]; exact Ag
    have T := (native_grid_to_residual hR AA E Q (i:=cutExp a δ) ((cutExp_limit a
      (RnCarlsonRecurrence.isSuccLimit_omega0_opow EP)).pos) RK G').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    change R 1 (v+a*cutExp a δ) (v+a*cutExp a δ+kappaVal R η)
    simpa only [K] using T JR.1
  have copy := pa
  obtain ⟨j,J⟩ := copy
  have Gr : R 1 g e := by
    have X := (kappaVal_spec hR (EA.trans AA)).2.1.1
    change R 1 (p+kappaVal R η) (p+lhVal η)
    rw [J]
    exact (smallInterval_recurrence hR a1 AA ai j _ _
      (EP.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 X
  have Re := (laws hR).trans Pg Gr
  have CA : e∈blockJBar R a q ∧ e ≤ lhVal a ∧ (q < muVal R a→e < lhVal a) := by
    rcases Q.lt_or_eq with I|I
    · have W := nuWidth_endpoint hR AA E I
      rw [ranked_nonterminal_width_exact hR AA E EP EA I,K,mul_add_one,←add_assoc] at W
      have Ev : e < nuVal R a (q+1) := ((add_lt_add_iff_left p).2 Rr).trans_eq W
      have El := Ev.trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2
      refine ⟨?_,El.le,fun _=>El⟩
      rw [blockJBar,if_pos I]
      exact ⟨le_self_add.trans le_self_add,Ev⟩
    · have GLe : g ≤ lhVal a := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q,Q,Ag⟩).2
      have A0 : a ≤ g := va.trans (le_self_add.trans le_self_add)
      have R0 := (kappaVal_spec hR AA).2.1.1
      rw [K] at R0
      have Tg := (laws hR).between R0 A0 GLe
      have Ee : e ≤ lhVal a := (kappaVal_spec hR AA).2.1.2 (K.symm ▸ (laws hR).trans Tg Gr)
      refine ⟨?_,Ee,fun H=>False.elim (H.ne I)⟩
      rw [blockJBar,if_neg I.not_lt]
      exact ⟨le_self_add.trans le_self_add,Ee⟩
  let y := v+a*(a*ω)
  let z := v+a*(a*ω+1)
  let s := z+1
  let d := v+a*(a*ω+2)
  have vy : v < y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have yz : y < z := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one _))
  have zs : z < s := lt_add_one z
  have sd : s < d := by
    have J : z+a=d := by
      change v+a*(a*ω+1)+a=v+a*(a*ω+2)
      rw [add_assoc,←mul_add_one,add_assoc (a*ω),one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 a1).trans_eq J
  have dp : d < p := by
    exact (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
      ((add_lt_add_iff_left (a*ω)).2 ((by simpa only [Nat.cast_two] using natCast_lt_omega0 2 : (2:O) < ω).trans_le
        (by simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 EP)))))
  have Grid (i : O) (Ii : v+a*i ≤ e) : R 2 v (v+a*i) := by
    have B := bar_bounds CA.1 le_self_add Ii
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B,K.symm ▸ dvd_add (K ▸ VX.2.1) (dvd_mul_right a i)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds CA.1 (vy.trans (yz.trans zs)).le (sd.trans (dp.trans PE)).le
    have SS : v+kappaVal R a*(a*ω+1)+1∈blockJBar R a q := by rwa [K]
    have T := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T W.1
  have RT := bar_rowone hR a1 AA ai Q CA.1
  refine ⟨⟨v,vp,y,z,s,d,p,⟨vy,yz,zs,sd,
    Grid _ ((yz.trans (zs.trans (sd.trans (dp.trans PE)))).le),
    Grid _ ((zs.trans (sd.trans (dp.trans PE))).le),Grid _ ((dp.trans PE).le),RS⟩,
    dp,PE,Grid _ PE.le,Re,RT,(p+·),
    shift_positive_seed_at_grid hR AA E K (K ▸ pa) (fun y Y=>⟨(YB y Y).1,(YB y Y).2.trans_lt Rr⟩),?_,
    (v+·),shift_positive_seed_at_grid hR AA E K (K ▸ VX.2.1) ZB,?_⟩,CA.2⟩
  · intro y P
    exact ⟨lt_add_of_pos_right _ (YB y P).1,(add_le_add_iff_left _).2 (YB y P).2⟩
  · intro z P
    have V0 : a ≤ cutGrid a δ := by
      simpa only [cutGrid,mul_one] using (mul_le_mul_right (one_le_iff_pos.2
        (cutExp_limit a (RnCarlsonRecurrence.isSuccLimit_omega0_opow EP)).pos) a)
    exact ⟨lt_add_of_pos_right _ (ZB z P).1,((add_le_add_iff_left _).2 ((ZB z P).2.le.trans V0)).trans le_self_add⟩

theorem rank_limit_excess_has_cofinal_donors {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (EP : 0 < η) (EA : η < a)
    (Q : rankedIndex a η ≤ muVal R a) (M : rankedCrest R a η < lhVal a) :
    ∀ z < a,∃ b,z < b ∧ b < a ∧ η < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η ≤ muVal R b := by
  intro z Z
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let c := max η z
  have ca : c < a := max_lt EA Z
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have Lh := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) Lh
  obtain ⟨U,UB,UR⟩ := canonical_positive_seed_rank hR (lhVal_mem (EA.trans AA)) (lt_add_one _)
  obtain ⟨W,_,_⟩ := actual_ranked_packet hR AH E EP EA Q U V
    (fun y Y=>⟨(UB y Y).1,Order.lt_add_one_iff.1 (UB y Y).2⟩) VB
  have R := (kappaVal_spec hR AA).2.1.1
  rw [K] at R
  obtain ⟨t,TA,x,X,F⟩ := reflect_ranked_packet hR R M W
  obtain ⟨b,BT,CB,BH,BE,QB⟩ := ranked_packet_normalizes hR EP (le_max_left η z)
    (c1.trans AA) (TA.trans_le AH) X F UR VR
  exact ⟨b,(le_max_right η z).trans_lt CB,BT.trans TA,(le_max_left η z).trans_lt CB,BH,BE,QB⟩

theorem first_ranked_principal_host_exact {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (EP : 0 < η)
    (M : IsLeast {b : O | η < b ∧ b ≤ nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η ≤ muVal R b} a) :
    muVal R a=rankedIndex a η ∧ lhVal a=rankedCrest R a η := by
  obtain ⟨EA,AH,E,Q⟩ := M.1
  have A := AH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨_,W,S⟩ := actual_ranked_packet hR AH E EP EA Q (∅ : Finset O) ∅
    (by simp) (by simp)
  have No : ¬rankedCrest R a η < lhVal a := by
    intro Bad
    obtain ⟨b,_,BA,EB,BH,BE,QB⟩ := rank_limit_excess_has_cofinal_donors hR AH E EP EA Q Bad
      0 (one_lt_of_eps E).pos
    exact BA.not_ge (M.2 ⟨EB,BH,BE,QB⟩)
  exact ⟨(le_of_not_gt (fun H=>No (S H))).antisymm Q,(le_of_not_gt No).antisymm W⟩

theorem exact_first_ranked_hosts_cofinal_below_native_three_chain {R : Rows}
    (hR : presents (·≤2) false R) {η : O} (EP : 0<η) (EH : η<nativeChainIndex 1) :
    ∃ a, IsLeast {b : O | η<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η≤muVal R b} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=rankedIndex a η ∧ lhVal a=rankedCrest R a η := by
  let H := nativeChainIndex 1
  obtain ⟨_,E,M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have Delta : (ω:O)^η<H := ((isNormal_opow one_lt_omega0).strictMono EH).trans_eq E
  have Q : rankedIndex H η<HeightStopsTerminalCaps.nextEps H :=
    ((isNormal_opow one_lt_omega0).strictMono (cut_exp_lt_next E Delta)).trans_eq
      (HeightStopsTerminalCaps.nextEps_isEps H)
  let P := {b : O | η<b ∧ b≤H ∧ IsEps b ∧ rankedIndex b η≤muVal R b}
  have D : H∈P := ⟨EH,le_rfl,E,Q.le.trans M⟩
  let a := sInf P
  have L : IsLeast P a := isLeast_csInf ⟨H,D⟩
  obtain ⟨U,V⟩ := first_ranked_principal_host_exact hR EP L
  refine ⟨a,L,(L.2 D).lt_of_ne ?_,U,V⟩
  intro Eq
  rw [Eq] at U
  exact U.not_gt (Q.trans_le M)

theorem any_ranked_limit_excess_has_cofinal_exact_donors {R : Rows}
    (hR : presents (·≤2) false R) {a η : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Q : rankedIndex a η≤muVal R a) (M : rankedCrest R a η<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ η<b ∧ IsEps b ∧
      muVal R b=rankedIndex b η ∧ lhVal b=rankedCrest R b η := by
  intro z Z
  obtain ⟨b0,Z0,A0,E0,H0,B0,Q0⟩ := rank_limit_excess_has_cofinal_donors hR AH E EP EA Q M z Z
  let D := {b : O | z<b ∧ η<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ rankedIndex b η≤muVal R b}
  let b := sInf D
  have L : IsLeast D b := isLeast_csInf ⟨b0,Z0,E0,H0,B0,Q0⟩
  obtain ⟨Zb,Eb,Hb,Bb,Qb⟩ := L.1
  obtain ⟨_,W,S⟩ := actual_ranked_packet hR Hb Bb EP Eb Qb (∅ : Finset O) ∅ (by simp) (by simp)
  have Stop : ¬rankedCrest R b η<lhVal b := by
    intro P
    obtain ⟨d,Zd,Db,Ed,Hd,Bd,Qd⟩ := rank_limit_excess_has_cofinal_donors hR Hb Bb EP Eb Qb P z Zb
    exact Db.not_ge (L.2 ⟨Zd,Ed,Hd,Bd,Qd⟩)
  exact ⟨b,Zb,(L.2 (show b0∈D from ⟨Z0,E0,H0,B0,Q0⟩)).trans_lt A0,Eb,Bb,
    (le_of_not_gt fun H=>Stop (S H)).antisymm Qb,(le_of_not_gt Stop).antisymm W⟩

theorem first_ranked_principal_hosts_increase {R : Rows} (hR : presents (·≤2) false R)
    {η θ a b : O} (EP : 0<η) (LT : η<θ)
    (A : IsLeast {c : O | η<c ∧ c≤nativeChainIndex 1 ∧ IsEps c ∧ rankedIndex c η≤muVal R c} a)
    (B : IsLeast {c : O | θ<c ∧ c≤nativeChainIndex 1 ∧ IsEps c ∧ rankedIndex c θ≤muVal R c} b) :
    a<b := by
  obtain ⟨TB,BH,BE,BQ⟩ := B.1
  have EB := LT.trans TB
  have Diff : rankedIndex b η<rankedIndex b θ := by
    apply (isNormal_opow one_lt_omega0).strictMono
    exact (add_lt_add_iff_left _).2 ((isNormal_opow one_lt_omega0).strictMono LT)
  have Q := Diff.trans_le BQ
  obtain ⟨_,_,W⟩ := actual_ranked_packet hR BH BE EP EB Q.le (∅ : Finset O) ∅ (by simp) (by simp)
  obtain ⟨c,_,CB,EC,CH,CE,CQ⟩ := rank_limit_excess_has_cofinal_donors hR BH BE EP EB Q.le (W Q)
    0 (one_lt_of_eps BE).pos
  exact (A.2 ⟨EC,CH,CE,CQ⟩).trans_lt CB

#print axioms any_ranked_limit_excess_has_cofinal_exact_donors
#print axioms first_ranked_principal_hosts_increase
#print axioms exact_first_ranked_hosts_cofinal_below_native_three_chain
#print axioms actual_ranked_packet
#print axioms rank_limit_excess_has_cofinal_donors
#print axioms first_ranked_principal_host_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize
