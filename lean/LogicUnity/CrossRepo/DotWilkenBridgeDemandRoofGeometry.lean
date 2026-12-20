import LogicUnity.CrossRepo.DotWilkenBridgePositiveCanonicalDemand
import LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofSyntax

namespace LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofGeometry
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
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt weak_bare_row rootedLeaf rooted_leaf_positive_transport)
open DotWilkenBridgeDemandRoofSyntax DotWilkenBridgePositiveCanonicalDemand
open DotWilkenBridgeNativeResidualUsesEarlierWall (ordinary_cycle_wall_residual_is_earlier_wall)
open DotAnswerCoreWall (rel1)
open DotWilkenBridgePureLimitTail DotWilkenBridgePureTailReflection
open Wilken2021 (opow_logend tEnd_le logend)
open RnSerialCalibration (rows_le)
noncomputable section
set_option maxHeartbeats 2200000

theorem exact_power_tail_second_grid_lower {R : Rows} (hR : presents (·≤2) false R)
    {a x y z u : O} (aA : a<A) (ep : (ω:O)^a=a)
    (M : muVal R a=(ω:O)^(a*ω))
    (xC : x∈CompI R a) (dx : kappaVal R a∣x) (f : Tail4 R x y z u) :
    nuVal R a (muVal R a)+kappaVal R a*(a*ω+1)≤z ∧ kappaVal R a∣z := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have k1 := native_kappa_gt_one hR aA ep
  have kp := zero_lt_one.trans k1
  obtain ⟨ξ,hξ,X⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 xC
  let v := nuVal R a ξ
  let k := kappaVal R a
  let q := a*ω
  have V := nuVal_mem_nuSet hR a1 aA ai hξ
  have vx := DotWilkenBridgeNativeCellFold.in_bar_lower X
  have Rx := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).2 ⟨X,dx⟩
  have Ry := presented_row_trans hR (by decide) Rx f.2.2.2.1
  have Rz := presented_row_trans hR (by decide) Rx f.2.2.2.2.1
  have Y := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 Ry
  have Z := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hξ).1 Rz
  have Yd : k∣y-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp V.2.1 (vx.trans f.1.le)).2 Y.2)
  have Zd : k∣z-v := (Ordinal.dvd_iff_mod_eq_zero).2
    ((rem_eq_zero_iff kp V.2.1 (vx.trans (f.1.trans f.2.1).le)).2 Z.2)
  obtain ⟨i,I⟩ := Yd
  obtain ⟨j,J⟩ := Zd
  have ey : v+k*i=y := (congrArg (v+·) I.symm).trans
    (Ordinal.add_sub_cancel_of_le (vx.trans f.1.le))
  have ez : v+k*j=z := (congrArg (v+·) J.symm).trans
    (Ordinal.add_sub_cancel_of_le (vx.trans (f.1.trans f.2.1).le))
  have ip : 0 < i := by
    by_contra! C
    have iz := nonpos_iff_eq_zero.1 C
    exact (vx.trans_lt f.1).ne (by simpa only [iz,mul_zero,add_zero] using ey)
  have ij : i<j := (mul_lt_mul_iff_right₀ kp).1
    ((add_lt_add_iff_left v).1 (ey.trans_lt (f.2.1.trans_eq ez.symm)))
  have wb := unmarked_tail_stays_enough hR aA ep hξ Ry Rz f.2.1 f.2.2.1 f.2.2.2.2.2
  have Q : R 1 y (z+1) := (laws hR).between f.2.2.2.2.2
    (f.2.1.le.trans le_self_add) (Order.add_one_le_of_lt f.2.2.1)
  have B : rel1 a (a*i) (a*j+1) := by
    have ub : v+k*j+1∈blockJBar R a ξ := by rw [ez]; exact wb
    have T := (native_grid_to_residual hR aA ep hξ (i:=i) (j:=j) (s:=1) ip k1 ub).1.1
      (by change R 1 (v+k*i) (v+k*j+1); rw [ey,ez]; exact Q)
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1] at T
    exact T
  have Qj : q+1≤j := by
    by_contra! t
    have Jq : j≤q := Order.lt_add_one_iff.1 t
    rcases Jq.lt_or_eq with l|e
    · exact no_grid_tail_before_cycle_limit ep ij l B
    · rw [e] at ij B
      obtain ⟨R,_,_⟩ := relative_first_cycle_limit_exact_lh ep
      simp only [relative_first_cycle_limit_ordinal ep] at R
      exact R _ ((mul_lt_mul_iff_right₀ ap).2 ij)
        (DotAnswerCoreWall.rel1_between ((mul_le_mul_iff_right₀ ap).2 ij.le) le_self_add B)
  have ξeq : ξ=muVal R a := by
    by_contra N
    have nt := hξ.lt_of_ne N
    have Ez := (isLhK_two_lh2_of_mem_compI hR aA V.1).2 z Rz
    rcases eq_zero_or_pos ξ with rfl|p
    · rw [lh2_nuVal_zero hR a1 aA ai,←nuVal_zero hR a1 aA ai] at Ez
      exact (vx.trans_lt (f.1.trans f.2.1)).not_ge Ez
    · have E := (opow_logend p.ne').trans_le (tEnd_le p.ne')
      have R : (ω:O)^logend ξ<(ω:O)^q := (E.trans_lt nt).trans_eq M
      have l := (opow_lt_opow_iff_right one_lt_omega0).1 R
      have T := native_lh2_from_powerCap_at_exponent hR aA ep nt p rfl
        (powerCap_first_cycles hR aA ep l (E.trans_lt nt))
      rw [T] at Ez
      have jl := (mul_le_mul_iff_right₀ kp).1
        ((add_le_add_iff_left v).1 (ez.trans_le Ez))
      exact ((jl.trans_lt l).trans (lt_add_one q)).not_ge Qj
  have L : v+k*(q+1)≤z := ez ▸ ((add_le_add_iff_left v).2
    ((mul_le_mul_iff_right₀ kp).2 Qj))
  exact ⟨ξeq ▸ L,Z.2⟩

theorem demand_frame_weak_bare {P Q : RoofPredicate} {R : Rows} {x e : O}
    (T : DemandFrame P Q R x e) : WeakBare R x e := by
  obtain ⟨y,z,s,T,_,_⟩ := T
  exact ⟨y,z,s,T.1,T.2.1.le,T.2.2⟩

theorem positive_cover_residual_cell {R : Rows} (hR : presents (·≤2) false R)
    {a z e : O} (aA : a<A) (E : IsEps a)
    (D : kappaVal R a∣z) (ZE : z≤e) (B : e<z+kappaVal R a)
    {c : Nat} (C : pattern 2 c) :
    PositiveCover c R z e ↔ PositiveCover c R 0 (e-z) := by
  obtain ⟨j,J⟩ := D
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Add (t : O) (T : z≤t) : z+(t-z)=t := Ordinal.add_sub_cancel_of_le T
  have T0 : z-z=0 := Ordinal.sub_self _
  have Cap : e-z<kappaVal R a := (add_lt_add_iff_left z).1 ((Add e ZE).trans_lt B)
  constructor
  · rintro ⟨f,U,F,Cov⟩
    let g (i : Fin (size c)) := f i-z
    have FG (i : Fin (size c)) : z+g i=f i := Add (f i) (U i).1.le
    have G0 (i : Fin (size c)) : 0<g i := by
      exact ((add_lt_add_iff_left z).1 (by simpa only [add_zero,FG] using (U i).1))
    have GX (i : Fin (size c)) : g i≤e-z := (add_le_add_iff_left z).1
      ((FG i).trans_le ((U i).2.trans_eq (Add e ZE).symm))
    refine ⟨g,fun i=>⟨G0 i,GX i⟩,fun i j IJ=>(add_lt_add_iff_left z).1
      ((FG i).trans_lt ((F IJ).trans_eq (FG j).symm)),?_⟩
    intro k K i l Code
    have IL := code_le_of_relation hR C (show k≤2 from by rcases K with rfl|rfl <;> decide) Code
    have GIL : g i≤g l := (add_le_add_iff_left z).1
      ((FG i).trans_le ((F.monotone IL).trans_eq (FG l).symm))
    have W := smallInterval_recurrence hR a1 aA ai j (g i) (g l) (G0 i) GIL ((GX l).trans Cap.le)
    rw [←J,FG i,FG l] at W
    have V := Cov k K i l Code
    rcases K with rfl|rfl
    · exact W.1.1 V
    · exact W.2.1 V
  · rintro ⟨f,U,F,Cov⟩
    let g (i : Fin (size c)) := z+f i
    refine ⟨g,fun i=>⟨lt_add_of_pos_right z (U i).1,
      ((add_le_add_iff_left z).2 (U i).2).trans_eq (Add e ZE)⟩,
      fun i j IJ=>(add_lt_add_iff_left z).2 (F IJ),?_⟩
    intro k K i l Code
    have IL := code_le_of_relation hR C (show k≤2 from by rcases K with rfl|rfl <;> decide) Code
    have W := smallInterval_recurrence hR a1 aA ai j (f i) (f l) (U i).1 (F.monotone IL)
      ((U l).2.trans Cap.le)
    rw [←J] at W
    have V := Cov k K i l Code
    rcases K with rfl|rfl
    · exact W.1.2 V
    · exact W.2.2 V

theorem exact_cycle_wall_before_next_crest_cell {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (C : ExactCycle R a) :
    lhVal a<(nuVal R a (idx a)+a*(a*ω+1))+a := by
  obtain ⟨B,E,M⟩ := C
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨x,X,_,W,_⟩ := ordinary_cycle_wall_residual_is_earlier_wall hR B E M
  have V := nu_limit_power hR aA E K ((idx_power E).trans_le M.ge)
  rw [W,V]
  exact (add_lt_add_iff_left _).2 ((lhVal_lt_kappaVal_of_lt hR X aA).trans_eq K)

theorem canonical_demand_in_grid_roof_forces_room {R : Rows}
    (hR : presents (·≤2) false R) {a x y z s e r : O} {c : Nat}
    (PC : pattern 2 c) (C0 : ∀ t,PositiveCover c R 0 t ↔ r≤t)
    (AB : a<FirstChartBeyondCycle R) (E : IsEps a) (C : x∈CompI R a)
    (D : kappaVal R a∣x) (T : RoofTail R x y z s e)
    (Cover : PositiveCover c R z e) : ExactCycle R a ∧ Room R a r := by
  obtain ⟨AC,_⟩ := exact_cycle_grid_roof_after_four_points hR AB E C D T
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have M := AC.2.2.trans (idx_power E).symm
  obtain ⟨L,DZ⟩ := exact_power_tail_second_grid_lower hR aA E M C D T.1
  have Kx := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
  have Wall := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans Kx T.2.2)
  have V := (exact_cycle_wall_before_next_crest_cell hR AC)
  have ZE := (T.1.2.2.1.trans T.2.1).le
  rw [M,K] at L
  have EB : e<z+kappaVal R a :=
    (Wall.trans_lt (V.trans_le (add_le_add_left L a))).trans_eq (by rw [K])
  have CV := (positive_cover_residual_cell hR aA E DZ ZE EB PC).1 Cover
  have R := (C0 (e-z)).1 CV
  have EA0 := (add_lt_add_iff_left z).1 ((Ordinal.add_sub_cancel_of_le ZE).trans_lt EB)
  refine ⟨AC,(R.trans_lt EA0).trans_eq K,?_⟩
  have H : z+r≤e := ((add_le_add_iff_left z).2 R).trans_eq (Ordinal.add_sub_cancel_of_le ZE)
  exact (by simpa only [offset,←add_assoc] using (add_le_add_left L r).trans (H.trans Wall))

theorem room_has_canonical_named_crest {R : Rows}
    (hR : presents (·≤2) false R) {a r : O} (C : ExactCycle R a) (RM : Room R a r) (RP : 1<r) :
    let v := nuVal R a (idx a)
    let z := v+a*(a*ω+1)
    ∃ y s, v+a≤y ∧ kappaVal R a∣z ∧
      RoofTail R v y z s (v+offset a r) := by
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
  let e := z+r
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vx : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have qp : 0<q := mul_pos ap omega0_pos
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap qp)
  have yz : y<z := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one q))
  have se : s<e := (add_lt_add_iff_left _).2 RP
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
  refine ⟨y,s,W,dvd_add V.2.1 (K.symm ▸ dvd_mul_right a (q+1)),?_⟩
  have Out : RoofTail R v y z s e := ⟨⟨vy,yz,lt_add_one z,Ry,Rz,RS⟩,se,Re⟩
  simpa only [offset,←add_assoc] using Out


#print axioms exact_power_tail_second_grid_lower
#print axioms positive_cover_residual_cell
#print axioms canonical_demand_in_grid_roof_forces_room
#print axioms room_has_canonical_named_crest
end
end LogicUnity.CrossRepo.DotWilkenBridgeDemandRoofGeometry
