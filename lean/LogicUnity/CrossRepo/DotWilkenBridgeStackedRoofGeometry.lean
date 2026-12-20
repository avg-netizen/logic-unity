import LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofSyntax

namespace LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofGeometry
open Ordinal Order OriginalProblems.Patterns Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnKappaIndex (laws)
open RnDepthTwo (Ex)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeCycleLimitAssembly (nu_limit_power)
open DotWilkenBridgeNativeSecondTower (G)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgePromotedTail
open DotWilkenBridgeSeedFamilyExtension
open RnCarlsonIncompressible
open DotWilkenBridgePacketDescent (LocalIso)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open AnswerCoreFirstChainThreshold
open Wilken2021 (IsEps one_lt_of_eps)
open DotWilkenBridgeStackedRoofSyntax DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeLimitRoofNormalize DotWilkenBridgeLimitRoofCalibrate
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeSignedPacketRoof (signed_payload_compresses_below_epsilon_base)
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 2200000

theorem room_two_has_canonical_bare_roof {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (C : ExactCycle R a) (RM : Room R a 2) :
    ∃ y z s, nuVal R a (idx a)+a≤y ∧
      RoofTail R (nuVal R a (idx a)) y z s (nuVal R a (idx a)+offset a 2) := by
  obtain ⟨AB,E,M⟩ := C
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have I : idx a≤muVal R a := ((idx_power E).trans M.symm).le
  let v := nuVal R a (idx a)
  let q := a*ω
  let y := v+a*q
  let z := v+a*(q+1)
  let s := z+1
  let e := z+2
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vx : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one q))
  have se : s<e := (add_lt_add_iff_left _).2 (by exact one_lt_two)
  have xb : e∈blockJBar R a (idx a) := by
    simpa only [offset,←add_assoc] using room_point_in_bar hR aA E K I RM le_rfl
  have zb := bar_bounds xb ((vy.trans yz).le) ((lt_add_one z).trans se).le
  have yb := bar_bounds xb vy.le (yz.trans ((lt_add_one z).trans se)).le
  have sb := bar_bounds xb (vy.trans (yz.trans (lt_add_one z))).le se.le
  have Ry := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2
    ⟨yb,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a q)⟩
  have Rz := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2
    ⟨zb,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a (q+1))⟩
  obtain ⟨_,LR,_⟩ := relative_first_cycle_limit_exact_lh E
  simp only [relative_first_cycle_limit_ordinal E] at LR
  have S' : v+kappaVal R a*(q+1)+1∈blockJBar R a (idx a) := by simpa only [K] using sb
  have T := (native_grid_to_residual hR aA E I (i:=q) qp (a1.trans_eq K.symm) S').1.2
  have RS : R 1 y s := by
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T LR.1
  have Ve := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai V.1 V.2.1 V.2.2
  have Re : R 1 v e := (laws hR).between Ve.1 (le_self_add.trans le_self_add)
    (by simpa only [offset,←add_assoc] using RM.2)
  have W : v+a≤y := (add_le_add_iff_left _).2 (by
    conv_lhs => rw [←mul_one a]
    exact (isNormal_mul_right ap).monotone (one_le_iff_pos.2 qp))
  refine ⟨y,z,s,W,?_⟩
  have Out : RoofTail R v y z s e := ⟨⟨vy,yz,lt_add_one z,Ry,Rz,RS⟩,se,Re⟩
  simpa only [offset,←add_assoc] using Out

theorem stack_zero_head_iff {R : Rows} {u e : O} :
    Head (RoofStack 0) R u e ↔ LimitHead R u e := by
  constructor
  · rintro ⟨x,U,y,z,s,T⟩; exact ⟨x,y,z,s,U,T⟩
  · rintro ⟨x,y,z,s,U,T⟩; exact ⟨x,U,y,z,s,T⟩

def Cell (R : Rows) (x y a : O) : Prop :=
  x+a≤y ∧ ∀ p q : O,0<p → p≤q → q<a →
    (R 1 (x+p) (x+q) ↔ R 1 p q) ∧ (R 2 (x+p) (x+q) ↔ R 2 p q)

theorem normalized_grid_tail_supplies_cell {R : Rows} (hR : presents (·≤2) false R)
    {x y z s e a d : O} (B : e<FirstChartBeyondCycle R) (AB : a<FirstChartBeyondCycle R)
    (E : IsEps a) (T : RoofTail R x y z s e) (DX : d≤x) (L : LocalIso R x e (·-d))
    (C : x-d∈CompI R a) (D : kappaVal R a∣(x-d)) (EL : e-d≤e) : Cell R x y a := by
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have T' := roofTail_map (f:=fun t : O=>t-d) T L
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨i,I,Bar⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have S := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨Bar,D⟩
  have V : nuVal R a i=x-d := (in_bar_lower Bar).antisymm (le_of_not_gt fun J=>
    no_proper_three_chain_below_native_first_host hR
      ((T'.1.2.1.trans (T'.1.2.2.1.trans T'.2.1)).trans_le EL |>.trans
        (B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)))
      J T'.1.1 S T'.1.2.2.2.1)
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (V.symm ▸ T'.1.2.2.2.1)).2
  obtain ⟨j,J⟩ := D
  obtain ⟨k,W⟩ := Y
  have JK := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
    (J.symm.trans_lt (T'.1.1.trans_eq W))
  have Q : x-d+a≤y-d := by
    conv_lhs => rw [J]
    have Kx : kappaVal R a*j+a=kappaVal R a*(j+1) := by rw [mul_add_one,K]
    rw [Kx,W]
    exact (isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone (Order.add_one_le_of_lt JK)
  have xe := T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))
  have X := Ordinal.add_sub_cancel_of_le DX
  have YY := Ordinal.add_sub_cancel_of_le (DX.trans T.1.1.le)
  have ax : x+a≤y := by
    have Z := (add_le_add_iff_left d).2 Q
    rwa [←add_assoc,X,YY] at Z
  refine ⟨ax,?_⟩
  intro p q P PQ QG
  have Qa := QG
  have Xp : x≤x+p := le_self_add
  have Xq : x≤x+q := le_self_add
  have Pe : x+p≤e :=
    ((add_lt_add_iff_left _).2 (PQ.trans_lt Qa)).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le)
  have Qe : x+q≤e :=
    ((add_lt_add_iff_left _).2 Qa).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1)).le)
  have shift (t : O) : (x+t)-d=(x-d)+t := by
    have Z := Ordinal.add_sub_cancel_of_le (DX.trans (le_self_add (a:=x) (b:=t)))
    have V : d+((x+t)-d)=d+((x-d)+t) := by rw [Z,←add_assoc,X]
    exact ((add_le_add_iff_left d).1 V.le).antisymm ((add_le_add_iff_left d).1 V.ge)
  have Native := smallInterval_recurrence hR a1 aA ai j p q P PQ (Qa.le.trans_eq K.symm)
  rw [←J] at Native
  obtain ⟨_,E1,E2⟩ := L (x+p) (x+q) Xp Pe Xq Qe
  dsimp only at E1 E2
  rw [shift p,shift q] at E1 E2
  exact ⟨E1.symm.trans Native.1,E2.symm.trans Native.2⟩

theorem nested_roof_normalizes_to_donor_with_earlier_inner {R : Rows}
    (hR : presents (·≤2) false R) {n : Nat} {u e : O}
    (B : e<FirstChartBeyondCycle R) (H : Head (RoofStack (n+1)) R u e) :
    ∃ a<e,ExactCycle R a ∧ Room R a 2 ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head (RoofStack n) R 0 t := by
  obtain ⟨x,U,y,z,s,T,p,⟨r,XR,J⟩,PY⟩ := H
  obtain ⟨a,AB,E,d,DX,L,C,D,EL,EW⟩ := normalize_roof_tail hR e B T
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨AC,RM⟩ := exact_cycle_grid_roof_after_four_points hR AB E C D TX
  have YE := TX.1.2.1.trans (TX.1.2.2.1.trans TX.2.1)
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt (TX.1.1.trans YE |>.trans_le EL)
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-d<nativeChainIndex 1 :=
    (YE.trans_le EL).trans (B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR))
  have V : nuVal R a i=x-d := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X TX.1.1 VV TX.1.2.2.2.1)
  have Y := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (V.symm ▸ TX.1.2.2.2.1)).1
  have ye := T.1.2.1.trans (T.1.2.2.1.trans T.2.1)
  have pe := (PY.trans ye).le
  have rp := bare_lt (stack_bare J)
  have r' : x-d<r-d := (L x r le_rfl (T.1.1.trans ye).le XR.le (rp.le.trans pe)).1.2 XR
  have py' : p-d<y-d := (L p y (XR.trans rp).le pe T.1.1.le ye.le).1.2 PY
  have rp' : r-d<p-d := (L r p XR.le (rp.le.trans pe) (XR.trans rp).le pe).1.2 rp
  have B' : RoofStack n R (r-d) (p-d) := stack_transports n J
    (fun l m P LM Q=>(L l m (XR.le.trans P) (LM.le.trans (Q.trans pe))
      (XR.le.trans (P.trans LM.le)) (Q.trans pe)).1.2 LM)
    (fun l m P LM Q=>⟨(L l m (XR.le.trans P) (LM.trans (Q.trans pe))
      (XR.le.trans (P.trans LM)) (Q.trans pe)).2.1.2,
      (L l m (XR.le.trans P) (LM.trans (Q.trans pe))
        (XR.le.trans (P.trans LM)) (Q.trans pe)).2.2.2⟩)
  obtain ⟨y',z',s',T'⟩ := stack_bare B'
  have DY : ¬kappaVal R a∣(r-d) := by
    intro Dr
    have BR := bar_bounds Y (V.trans_le r'.le) (rp'.trans py').le
    have Rr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BR,Dr⟩
    have Y' : y'<nativeChainIndex 1 :=
      (T'.1.2.1.trans (T'.1.2.2.1.trans T'.2.1)).trans (py'.trans YH)
    exact no_proper_three_chain_below_native_first_host hR Y' (V.trans_lt r') T'.1.1 Rr T'.1.2.2.2.1
  obtain ⟨f,FB,F⟩ := signed_payload_compresses_below_epsilon_base hR aA E DY
    (bare_row (stack_bare B'))
  have W := stack_transports n B'
    (fun l m P Q U=>(F l m P (Q.le.trans U) (P.trans Q.le) U).1.2 Q)
    (fun l m P Q U=>⟨(F l m P (Q.trans U) (P.trans Q) U).2.1.2,
      (F l m P (Q.trans U) (P.trans Q) U).2.2.2⟩)
  have Cell := normalized_grid_tail_supplies_cell hR B AB E T DX L C D EL
  exact ⟨a,aE,AC,RM,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

theorem head_zero_normalizes_with_room_two {R : Rows}
    (hR : presents (·≤2) false R) {u e : O}
    (B : e<FirstChartBeyondCycle R) (H : Head (RoofStack 0) R u e) :
    ∃ a<e,ExactCycle R a ∧ Room R a 2 ∧
      ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a := by
  obtain ⟨x,U,y,z,s,T⟩ := H
  obtain ⟨a,AB,E,d,DX,L,C,D,EL,EW⟩ := normalize_roof_tail hR e B T
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
  have aA := AB.trans (firstChartBeyondCycle_spec hR).1.1
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt
    (TX.1.1.trans (TX.1.2.1.trans (TX.1.2.2.1.trans TX.2.1)) |>.trans_le EL)
  obtain ⟨Q,Room⟩ := exact_cycle_grid_roof_after_four_points hR AB E C D TX
  exact ⟨a,aE,Q,Room,x,y,U,T.1.2.1.trans (T.1.2.2.1.trans T.2.1),T.1.2.2.2.1,
    normalized_grid_tail_supplies_cell hR B AB E T DX L C D EL⟩

theorem stack_promotes_into_room_two {R : Rows}
    (hR : presents (·≤2) false R) {n : Nat} {a c : O}
    (C : ExactCycle R a) (RM : Room R a 2) (CA : c<a) (H : Head (RoofStack n) R 0 c) :
    Head (RoofStack (n+1)) R 0 (nuVal R a (idx a)+offset a 2) := by
  obtain ⟨y,z,s,Y,T⟩ := room_two_has_canonical_bare_roof hR C RM
  obtain ⟨AB,E,M⟩ := C
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have I := ((idx_power E).trans M.symm).le
  let v := nuVal R a (idx a)
  have V := nuVal_mem_nuSet hR a1 aA ai I
  obtain ⟨j,J⟩ := V.2.1
  have Row (p q : O) (P : 0<p) (PQ : p≤q) (Q : q≤c) :
      (R 1 (v+p) (v+q) ↔ R 1 p q) ∧ (R 2 (v+p) (v+q) ↔ R 2 p q) := by
    dsimp only [v]
    rw [J]
    exact smallInterval_recurrence hR a1 aA ai j p q P PQ ((Q.trans CA.le).trans_eq K.symm)
  have HP : Head (RoofStack n) R v (v+c) := by
    change (stackedLeaf n a a1.pos).head R v (v+c)
    simpa only [add_zero] using stacked_leaf_transports n a a1.pos R (v+·) 0 c
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) Row H
  exact ⟨v,a1.pos.trans_le (K.symm.trans_le V.1.1),y,z,s,T,v+c,HP,
    ((add_lt_add_iff_left _).2 CA).trans_le Y⟩

#print axioms normalized_grid_tail_supplies_cell
#print axioms nested_roof_normalizes_to_donor_with_earlier_inner
#print axioms head_zero_normalizes_with_room_two
#print axioms stack_promotes_into_room_two
end
end LogicUnity.CrossRepo.DotWilkenBridgeStackedRoofGeometry
