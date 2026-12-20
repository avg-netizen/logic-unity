import LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofSyntax

namespace LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofGeometry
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
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeStackedRoofGeometry
open DotWilkenBridgeLeastPureTail (exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (grid_root_pure_limit_tail_gate)
noncomputable section
set_option maxHeartbeats 2200000

def WeakBare (R : Rows) (x e : O) : Prop :=
  ∃ y z s,Tail4 R x y z s ∧ s≤e ∧ R 1 x e

theorem weak_bare_lt {R : Rows} {x e : O} (H : WeakBare R x e) : x<e := by
  obtain ⟨y,z,s,⟨X,Y,Z,_,_,_⟩,S,_⟩ := H
  exact X.trans (Y.trans (Z.trans_le S))

theorem weak_bare_row {R : Rows} {x e : O} (H : WeakBare R x e) : R 1 x e := by
  obtain ⟨_,_,_,_,_,R⟩ := H
  exact R

theorem frame_weak_bare {R : Rows} {x e : O} {k : Nat} {P : RoofPredicate}
    (T : Frame k P R x e) : WeakBare R x e := by
  obtain ⟨y,z,s,Roof,_,_⟩ := T
  exact ⟨y,z,s,Roof.1,Roof.2.1.le,Roof.2.2⟩

theorem rooted_head_ex {P : RoofPredicate} {R : Rows} (B : Ex R (P R))
    (Proper : ∀ x e,P R x e→x≤e) : Ex R (Head P R) :=
  Ex.lt.comp B Proper

def rootedLeaf (P : RoofPredicate) (σ : O) (Pos : 0<σ)
    (X : ∀ R, Ex R (P R)) (Pr : ∀ R x e,P R x e→x<e) : Leaf where
  level := σ
  positive := Pos
  head := Head P
  ex := fun R=>rooted_head_ex (X R) (fun x e T=>(Pr R x e T).le)
  lt := fun ⟨_,U,T⟩=>U.trans (Pr _ _ _ T)
  mono := fun H ⟨x,L,T⟩=>⟨x,H.trans_lt L,T⟩

theorem rooted_leaf_positive_transport {P : RoofPredicate} {σ : O} (Pos : 0<σ)
    (X : ∀ R, Ex R (P R)) (Pr : ∀ R x e,P R x e→x<e) (T : Transports P) :
    PositiveTransport (rootedLeaf P σ Pos X Pr) := by
  rintro R f u e F Row ⟨x,U,H⟩
  exact ⟨f x,F U,T H (fun _ _ _ L _=>F L)
    (fun p q XP PQ QE=>⟨(Row p q (U.trans_le XP) PQ QE).1.2,
      (Row p q (U.trans_le XP) PQ QE).2.2⟩)⟩

theorem long_grid_roof_forces_exact_room {R : Rows} (hR : presents (·≤2) false R)
    {a x y z s e : O} {k : Nat}
    (AB : a<FirstChartBeyondCycle R) (E : IsEps a) (C : x∈CompI R a)
    (D : kappaVal R a∣x) (T : RoofTail R x y z s e) (G : Gap (k+1) s e) :
    ExactCycle R a ∧ Room R a ((k+2:Nat):O) := by
  obtain ⟨AC,_⟩ := exact_cycle_grid_roof_after_four_points hR AB E C D T
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have M := AC.2.2.trans (idx_power E).symm
  have Kx := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
  have Wall := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans Kx T.2.2)
  have Low := exact_power_tail_lower hR aA E M C D T.1
  rw [M,K] at Low
  have I := (add_le_add_left Low ((k+1:Nat):O)).trans (G.trans Wall)
  have J : (1:O)+((k+1:Nat):O)=((k+2:Nat):O) := by
    have A : 1+(k+1)=k+2 := by omega
    conv_lhs => rw [←Nat.cast_one,←Nat.cast_add,A]
  rw [add_assoc,J] at I
  exact ⟨AC,(natCast_lt_omega0 _).trans_le (Wilken2021.omega0_le_of_opow_self E),
    by simpa only [offset,←add_assoc] using I⟩

theorem finite_room_has_canonical_long_roof {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (k : Nat) (C : ExactCycle R a)
    (RM : Room R a ((k+2:Nat):O)) :
    ∃ y z s, nuVal R a (idx a)+a≤y ∧
      RoofTail R (nuVal R a (idx a)) y z s (nuVal R a (idx a)+offset a ((k+2:Nat):O)) ∧
      Gap (k+1) s (nuVal R a (idx a)+offset a ((k+2:Nat):O)) := by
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
  let e := z+((k+2:Nat):O)
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vx : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one q))
  have se : s<e := (add_lt_add_iff_left _).2 (by exact_mod_cast (show (1:Nat)<k+2 by omega))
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
  have GP : Gap (k+1) s e := by
    unfold Gap s e
    rw [add_assoc]
    have J : (1:O)+((k+1:Nat):O)=((k+2:Nat):O) := by
      have A : 1+(k+1)=k+2 := by omega
      conv_lhs => rw [←Nat.cast_one,←Nat.cast_add,A]
    rw [J]
  simpa only [offset,←add_assoc] using And.intro Out GP

theorem long_frame_normalizes_to_donor_with_earlier_inner {R : Rows}
    (hR : presents (·≤2) false R) {k : Nat} {P : RoofPredicate} {u e : O}
    (HP : Transports P) (BP : ∀ R x e,P R x e → WeakBare R x e)
    (B : e<FirstChartBeyondCycle R) (H : Head (Frame k P) R u e) :
    ∃ a<e,ExactCycle R a ∧ Room R a ((k+2:Nat):O) ∧ (∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y a) ∧
      ∃ t<a,Head P R 0 t := by
  obtain ⟨x,U,y,z,s,T,⟨p,⟨r,XR,J⟩,PY⟩,GapOld⟩ := H
  obtain ⟨a,AB,E,d,DX,L,C,D,EL,EW⟩ := normalize_roof_tail hR e B T
  have TX := roofTail_map (f:=fun t : O=>t-d) T L
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have GapNew := gap_moves_increasing GapOld (f:=fun t : O=>t-d) (fun p q P Q F=>
    (L p q ((T.1.1.trans (T.1.2.1.trans T.1.2.2.1)).le.trans P)
      (Q.le.trans F) ((T.1.1.trans (T.1.2.1.trans T.1.2.2.1)).le.trans (P.trans Q.le)) F).1.2 Q)
  obtain ⟨AC,RM⟩ := long_grid_roof_forces_exact_room hR AB E C D TX GapNew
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
  have rp := weak_bare_lt (BP _ _ _ J)
  have r' : x-d<r-d := (L x r le_rfl (T.1.1.trans ye).le XR.le (rp.le.trans pe)).1.2 XR
  have py' : p-d<y-d := (L p y (XR.trans rp).le pe T.1.1.le ye.le).1.2 PY
  have rp' : r-d<p-d := (L r p XR.le (rp.le.trans pe) (XR.trans rp).le pe).1.2 rp
  have B' : P R (r-d) (p-d) := HP J
    (fun l m P LM Q=>(L l m (XR.le.trans P) (LM.le.trans (Q.trans pe))
      (XR.le.trans (P.trans LM.le)) (Q.trans pe)).1.2 LM)
    (fun l m P LM Q=>⟨(L l m (XR.le.trans P) (LM.trans (Q.trans pe))
      (XR.le.trans (P.trans LM)) (Q.trans pe)).2.1.2,
      (L l m (XR.le.trans P) (LM.trans (Q.trans pe))
        (XR.le.trans (P.trans LM)) (Q.trans pe)).2.2.2⟩)
  obtain ⟨y',z',s',T'⟩ := BP _ _ _ B'
  have DY : ¬kappaVal R a∣(r-d) := by
    intro Dr
    have BR := bar_bounds Y (V.trans_le r'.le) (rp'.trans py').le
    have Rr := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BR,Dr⟩
    have Y' : y'<nativeChainIndex 1 :=
      (T'.1.2.1.trans (T'.1.2.2.1.trans_le T'.2.1)).trans (py'.trans YH)
    exact no_proper_three_chain_below_native_first_host hR Y' (V.trans_lt r') T'.1.1 Rr T'.1.2.2.2.1
  obtain ⟨f,FB,F⟩ := signed_payload_compresses_below_epsilon_base hR aA E DY
    (weak_bare_row (BP _ _ _ B'))
  have W := HP B'
    (fun l m P Q U=>(F l m P (Q.le.trans U) (P.trans Q.le) U).1.2 Q)
    (fun l m P Q U=>⟨(F l m P (Q.trans U) (P.trans Q) U).2.1.2,
      (F l m P (Q.trans U) (P.trans Q) U).2.2.2⟩)
  have Cell := normalized_grid_tail_supplies_cell hR B AB E T DX L C D EL
  exact ⟨a,aE,AC,RM,⟨x,y,U,ye,T.1.2.2.2.1,Cell⟩,_,(FB _ rp'.le le_rfl).2.trans_eq K,
    _,(FB _ le_rfl rp'.le).1,W⟩

theorem head_promotes_into_finite_room {R : Rows}
    (hR : presents (·≤2) false R) {k : Nat} {P : RoofPredicate} {a c : O}
    (XP : ∀ R,Ex R (P R)) (PP : ∀ R x e,P R x e→x<e) (TP : Transports P)
    (C : ExactCycle R a) (RM : Room R a ((k+2:Nat):O)) (CA : c<a) (H : Head P R 0 c) :
    Head (Frame k P) R 0 (nuVal R a (idx a)+offset a ((k+2:Nat):O)) := by
  obtain ⟨y,z,s,Y,T,GP⟩ := finite_room_has_canonical_long_roof hR k C RM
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
  have HP : Head P R v (v+c) := by
    change (rootedLeaf P a a1.pos XP PP).head R v (v+c)
    simpa only [add_zero] using rooted_leaf_positive_transport a1.pos XP PP TP R (v+·) 0 c
      (fun _ _ L=>(add_lt_add_iff_left _).2 L) Row H
  exact ⟨v,a1.pos.trans_le (K.symm.trans_le V.1.1),y,z,s,T,⟨v+c,HP,((add_lt_add_iff_left _).2 CA).trans_le Y⟩,GP⟩


#print axioms long_grid_roof_forces_exact_room
#print axioms finite_room_has_canonical_long_roof
#print axioms long_frame_normalizes_to_donor_with_earlier_inner
#print axioms head_promotes_into_finite_room
end
end LogicUnity.CrossRepo.DotWilkenBridgeVariableRoofGeometry
