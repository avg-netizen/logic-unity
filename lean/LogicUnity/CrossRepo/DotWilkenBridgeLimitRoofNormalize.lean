import LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofHead

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofNormalize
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
noncomputable section
set_option maxHeartbeats 2900000

theorem subtract_nongrid_full_local_iso {R : Rows}
    (hR : presents (·≤2) false R) {a x e : O} (aA : a<A) (E : IsEps a)
    (X : ¬ kappaVal R a∣x) (H : R 1 x e) :
    let d := kappaVal R a*(x/kappaVal R a)
    d<x ∧ e-d<kappaVal R a ∧ LocalIso R x e (·-d) := by
  let k := kappaVal R a
  let j := x/k
  let d := k*j
  let r := x%k
  let f (p : O) := p-d
  have kp := (native_kappa_gt_one hR aA E).pos
  have rp := pos_iff_ne_zero.2 (fun eq=>X (Ordinal.dvd_iff_mod_eq_zero.2 eq))
  have rk := Ordinal.mod_lt x kp.ne'
  have EQ : d+r=x := Ordinal.div_add_mod x k
  have Roof : e<d+k := positive_residual_cannot_leave_cell hR aA E rp rk (EQ.symm ▸ H)
  have DX : d<x := (lt_add_of_pos_right d rp).trans_eq EQ
  have FF (p : O) (P : x≤p) : d+f p=p := Ordinal.add_sub_cancel_of_le (DX.le.trans P)
  have FB (p : O) (P : x≤p) (U : p≤e) : 0<f p ∧ f p<k := by
    have W : r≤f p := (add_le_add_iff_left d).1 (EQ.trans_le (P.trans_eq (FF p P).symm))
    exact ⟨rp.trans_le W,(add_lt_add_iff_left d).1 ((FF p P).trans_lt (U.trans_lt Roof))⟩
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have xe := rows_le hR (by decide) H
  refine ⟨DX,(FB e xe le_rfl).2,?_⟩
  intro p q P U Q V
  have OP : f p<f q ↔ p<q := by
    constructor
    · intro l; exact (FF p P).symm.trans_lt (((add_lt_add_iff_left d).2 l).trans_eq (FF q Q))
    · intro l; exact (add_lt_add_iff_left d).1 ((FF p P).trans_lt (l.trans_eq (FF q Q).symm))
  refine ⟨OP,?_⟩
  by_cases T : p≤q
  · have T' : f p≤f q := (add_le_add_iff_left d).1 ((FF p P).trans_le (T.trans_eq (FF q Q).symm))
    have L := smallInterval_recurrence hR a1 aA ai j (f p) (f q)
      (FB p P U).1 T' (FB q Q V).2.le
    change (R 1 (d+f p) (d+f q) ↔ _) ∧ (R 2 (d+f p) (d+f q) ↔ _) at L
    rw [FF p P,FF q Q] at L
    exact ⟨L.1.symm,L.2.symm⟩
  · have T' : ¬ f p≤f q := fun h=>T ((FF p P).symm.trans_le
      (((add_le_add_iff_left d).2 h).trans_eq (FF q Q)))
    exact ⟨iff_of_false (fun h=>T' (rows_le hR (by decide) h)) (fun h=>T (rows_le hR (by decide) h)),
      iff_of_false (fun h=>T' (rows_le hR (by decide) h)) (fun h=>T (rows_le hR (by decide) h))⟩

/-- The normalization is a translation of the whole interval, not
merely a copy of the five marked points. -/
theorem normalize_roof_tail {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (e : O) {x y z s : O}, e<FirstChartBeyondCycle R → RoofTail R x y z s e →
      ∃ a<FirstChartBeyondCycle R, IsEps a ∧ ∃ d≤x,
      LocalIso R x e (·-d) ∧ x-d∈CompI R a ∧ kappaVal R a∣(x-d) ∧
      e-d≤e ∧ e-d≤lhVal a := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e IH =>
    intro x y z s B T
    have xY := T.1.1
    have xe := xY.trans (T.1.2.1.trans (T.1.2.2.1.trans T.2.1))
    have eH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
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
        ∃ b<FirstChartBeyondCycle R, IsEps b ∧ ∃ c≤x,
          LocalIso R x e (·-c) ∧ x-c∈CompI R b ∧ kappaVal R b∣(x-c) ∧
            e-c≤e ∧ e-c≤lhVal b := by
      obtain ⟨b,bB,EB,c,cx,Q',CX,GD,EL,LH⟩ := IH (e-d) F (F.trans B) (roofTail_map (f:=fun t : O=>t-d) T Q)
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

#print axioms subtract_nongrid_full_local_iso
#print axioms normalize_roof_tail
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitRoofNormalize
