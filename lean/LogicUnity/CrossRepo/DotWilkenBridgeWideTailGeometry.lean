import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapRepairedWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideTailGeometry
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open Alexander313.Carlson (coreBound)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le rows2_rows1)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeFiniteCycleIteration (first_limit_ordinary_no_extras)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4 exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (positive_residual_cannot_leave_cell grid_root_pure_limit_tail_gate)
open DotWilkenBridgePacketDescent (LocalIso subtract_min_root_local_iso
  no_proper_three_chain_below_native_first_host)
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open Wilken2021 (IsEps one_lt_of_eps)
open DotWilkenBridgeLimitRoofNormalize (subtract_nongrid_full_local_iso)
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt weak_bare_row)
noncomputable section
set_option maxHeartbeats 2900000

def WeakRoof (R : Rows) (x y z s e : O) : Prop := Tail4 R x y z s ∧ s≤e ∧ R 1 x e

theorem weakRoof_map {R : Rows} {x y z s e : O} {f : O→O}
    (T : WeakRoof R x y z s e) (L : LocalIso R x e f) :
    WeakRoof R (f x) (f y) (f z) (f s) (f e) := by
  obtain ⟨⟨X,Y,Z,R1,R2,R3⟩,S,R4⟩ := T
  have Yx := X.le
  have Zx := X.le.trans Y.le
  have Sx := Zx.trans Z.le
  have Se := S
  have Ze := Z.le.trans Se
  have Ye := Y.le.trans Ze
  have Xe := X.le.trans Ye
  obtain ⟨X',_,R1'⟩ := L x y le_rfl Xe Yx Ye
  obtain ⟨Y',_,_⟩ := L y z Yx Ye Zx Ze
  obtain ⟨Z',_,_⟩ := L z s Zx Ze Sx Se
  have S' := L.le Sx Se le_rfl
  exact ⟨⟨X'.2 X,Y'.2 Y,Z'.2 Z,R1'.2 R1,(L x z le_rfl Xe Zx Ze).2.2.2 R2,
    (L y s Yx Ye Sx Se).2.1.2 R3⟩,S',(L x e le_rfl Xe Xe le_rfl).2.1.2 R4⟩

theorem normalize_weak_roof_below_three_chain {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (e : O) {x y z s : O}, e<nativeChainIndex 1 → WeakRoof R x y z s e →
      ∃ a<nativeChainIndex 1, IsEps a ∧ ∃ d≤x,
      LocalIso R x e (·-d) ∧ x-d∈CompI R a ∧ kappaVal R a∣(x-d) ∧
      e-d≤e ∧ e-d≤lhVal a := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e IH =>
    intro x y z s B T
    have xY := T.1.1
    have xe := xY.trans (T.1.2.1.trans (T.1.2.2.1.trans_le T.2.1))
    have eH := B
    have hA := nativeChainIndex_lt_A 1
    have hK := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
    have xC : x<coreBound := (xe.trans eH).trans (hK ▸ kappaVal_lt_coreBound hR hA)
    let a := kIndex x
    have aA := (kIndex_spec_of_lt_coreBound xC).1
    have C := (kIndex_eq_iff_mem_compI hR aA).1 (rfl : kIndex x=a)
    let k := kappaVal R a
    have ax : a≤x := (le_kappaVal hR aA).trans C.1
    have ab := ax.trans_lt (xe.trans B)
    have R0 := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
    have eL := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans R0 T.2.2)
    have recurse (d : O) (D : d≤x) (Q : LocalIso R x e (·-d)) (F : e-d<e) :
        ∃ b<nativeChainIndex 1, IsEps b ∧ ∃ c≤x,
          LocalIso R x e (·-c) ∧ x-c∈CompI R b ∧ kappaVal R b∣(x-c) ∧
            e-c≤e ∧ e-c≤lhVal b := by
      obtain ⟨b,bB,EB,c,cx,Q',CX,GD,EL,LH⟩ := IH (e-d) F (F.trans B) (weakRoof_map (f:=fun t : O=>t-d) T Q)
      have l (p : O) (P : x≤p) : d+(p-d)=p := Ordinal.add_sub_cancel_of_le (D.trans P)
      have cd : d+c≤x := ((add_le_add_iff_left d).2 cx).trans_eq (l x le_rfl)
      have cc (p : O) (P : x≤p) : p-(d+c)=p-d-c := by
        have L := (add_le_add_iff_left d).1 ((l x le_rfl).trans_le (P.trans_eq (l p P).symm))
        have S := Ordinal.add_sub_cancel_of_le (cx.trans L)
        have J : d+c+(p-(d+c))=d+c+(p-d-c) := by
          rw [Ordinal.add_sub_cancel_of_le (cd.trans P),add_assoc,S,l p P]
        exact ((add_le_add_iff_left (d+c)).1 J.le).antisymm ((add_le_add_iff_left (d+c)).1 J.ge)
      refine ⟨b,bB,EB,d+c,cd,?_,?_,?_,?_,?_⟩
      · intro p q P PU U UU
        obtain ⟨F1,F2,F3⟩ := Q p q P PU U UU
        obtain ⟨Z1,Z2,Z3⟩ := Q' (p-d) (q-d) (Q.le le_rfl P PU) (Q.le P PU le_rfl)
          (Q.le le_rfl U UU) (Q.le U UU le_rfl)
        dsimp only
        rw [cc p P,cc q U]
        exact ⟨Z1.trans F1,Z2.trans F2,Z3.trans F3⟩
      · rwa [cc x le_rfl]
      · rwa [cc x le_rfl]
      · rw [cc e xe.le]; exact EL.trans F.le
      · rwa [cc e xe.le]
    by_cases E : IsEps a
    · by_cases GD : k∣x
      · refine ⟨a,ab,E,0,zero_le,?_,?_,?_,?_,?_⟩
        · intro p q _ _ _ _; simp
        · simpa only [Ordinal.sub_zero] using C
        · simpa only [Ordinal.sub_zero] using GD
        · simp only [Ordinal.sub_zero,le_refl]
        · simpa only [Ordinal.sub_zero] using eL
      · obtain ⟨D,L,Q⟩ := subtract_nongrid_full_local_iso hR aA E GD T.2.2
        exact recurse _ D.le Q (L.trans_le (C.1.trans xe.le))
    · have ap : 0<a := by
        by_contra! P
        have Z := nonpos_iff_eq_zero.1 P
        change e≤lhVal a at eL
        rw [Z,lhVal_zero] at eL
        exact xe.not_ge (eL.trans zero_le)
      obtain ⟨p,q,J,W⟩ := exists_add_opow_last a ap
      have qa : q<a := by
        have le := (Ordinal.right_le_opow q one_lt_omega0).trans W
        refine le.lt_of_ne fun T=>E ?_
        rw [←T]
        exact (W.trans_eq T.symm).antisymm (Ordinal.right_le_opow q one_lt_omega0)
      have Wall : lhVal a=k+lhVal q := by
        dsimp only [k]; rw [J]; exact lhVal_add_opow hR (J ▸ aA)
      have kx : k<x := C.1.lt_of_ne (fun Eq=>
        RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
          (Eq ▸ (kappaVal_spec hR aA).1) xY T.1.2.2.2.1)
      have L := subtract_min_root_local_iso (d:=e) hR (kappaVal_spec hR aA).1 kx
      have FD := Ordinal.add_sub_cancel_of_le (kx.le.trans xe.le)
      have FDL : e-k≤lhVal q :=
        (add_le_add_iff_left k).1 (FD.trans_le (eL.trans_eq Wall))
      exact recurse k kx.le L (FDL.trans_lt ((lhVal_lt_kappaVal_of_lt hR qa aA).trans (kx.trans xe)))

theorem wide_normalized_grid_tail_supplies_cell {R : Rows} (hR : presents (·≤2) false R)
    {x y z s e a d : O} (B : e<nativeChainIndex 1) (AB : a<nativeChainIndex 1)
    (E : IsEps a) (T : WeakRoof R x y z s e) (DX : d≤x) (L : LocalIso R x e (·-d))
    (C : x-d∈CompI R a) (D : kappaVal R a∣(x-d)) (EL : e-d≤e) : Cell R x y a := by
  have AH := AB
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have T' := weakRoof_map (f:=fun t : O=>t-d) T L
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨i,I,Bar⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have S := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨Bar,D⟩
  have V : nuVal R a i=x-d := (in_bar_lower Bar).antisymm (le_of_not_gt fun J=>
    no_proper_three_chain_below_native_first_host hR
      ((T'.1.2.1.trans (T'.1.2.2.1.trans_le T'.2.1)).trans_le EL |>.trans
        B)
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
  have xe := T.1.1.trans (T.1.2.1.trans (T.1.2.2.1.trans_le T.2.1))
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
    ((add_lt_add_iff_left _).2 (PQ.trans_lt Qa)).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans_le T.2.1)).le)
  have Qe : x+q≤e :=
    ((add_lt_add_iff_left _).2 Qa).le.trans (ax.trans (T.1.2.1.trans (T.1.2.2.1.trans_le T.2.1)).le)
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

#print axioms normalize_weak_roof_below_three_chain
#print axioms wide_normalized_grid_tail_supplies_cell
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideTailGeometry
