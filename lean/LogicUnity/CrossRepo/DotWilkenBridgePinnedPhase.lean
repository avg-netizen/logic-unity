import LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseCut
import LogicUnity.CrossRepo.DotWilkenBridgeDonorSelection

namespace LogicUnity.CrossRepo.DotWilkenBridgePinnedPhase
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstPhaseBar DotWilkenBridgeMarkedRebase DotWilkenBridgeFirstPhaseCut
open RnSerialCalibration (rows2_rows1 rows_refl)
noncomputable section
set_option maxHeartbeats 1350000

theorem pinned_first_phase_crest_copy {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    (P : O→Prop) (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ P b)
    (Y : Finset O) (Yb : ∀ y∈Y, kappaVal R a≤y ∧ y≤crest R a) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ P b ∧
      ∃ f : O→O, IsCovering R Y f ∧
        (∀ y∈Y, kappaVal R b≤f y ∧ f y≤crest R b) ∧
        ∀ y∈Y, y=nuVal R a (a*ω) ↔ f y=nuVal R b (b*ω) := by
  let v := nuVal R a (a*ω)
  let X := Y.filter (·<v)
  let T := Y.filter (v≤·)
  have Xb (x : O) (xX : x∈X) : kappaVal R a≤x ∧ x<v :=
    ⟨(Yb _ (Finset.mem_filter.1 xX).1).1,(Finset.mem_filter.1 xX).2⟩
  have Tb (x : O) (xT : x∈T) : v≤x ∧ x≤crest R a :=
    ⟨(Finset.mem_filter.1 xT).2,(Yb _ (Finset.mem_filter.1 xT).1).2⟩
  have Rep (x : O) (xT : x∈T) : ∃ y : Addr, addrOK R a y ∧ v+off R a y=x := by
    have J := Ordinal.add_sub_cancel_of_le (Tb x xT).1
    have M : x-v≤kappaVal R a*(a+1) := (add_le_add_iff_left _).1 (J.trans_le (Tb x xT).2)
    obtain ⟨y,B,D⟩ := off_representation hR aA ea M
    exact ⟨y,B,(congrArg (v+·) D).trans J⟩
  let c := fun x : O=>if h : x∈T then (Rep x h).choose else ⟨.endpoint,0⟩
  have C (x : O) (xT : x∈T) : addrOK R a (c x) ∧ v+off R a (c x)=x := by
    simp only [c,dif_pos xT]; exact (Rep x xT).choose_spec
  let s := fun x : O=>match (c x).j with | .small q => q | _ => 0
  let d := fun x : O=>max (s x) (kIndex (c x).r)
  let U := T.image d
  let m := if h : U.Nonempty then U.max' h else 0
  have ap := (admissible_epsilon ea).1.pos
  have Da (x : O) (xT : x∈T) : d x<a := by
    have A := (C x xT).1
    refine max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 A.2.1)
    have Q := A.1
    unfold s
    cases h : (c x).j with
    | small q => simpa only [h,slotOK] using Q
    | moving => exact ap
    | endpoint => exact ap
  have ma : m<a := by
    unfold m
    split_ifs with h
    · obtain ⟨x,xT,Q⟩ := Finset.mem_image.1 (Finset.max'_mem U h)
      rw [←Q]; exact Da x xT
    · exact ap
  obtain ⟨b,L,ba,eb,Hb,Pb,f,FX,bX,gate,noA,noB⟩ :=
    DotWilkenBridgeDonorSelection.cofinal_first_phase_transfer_where hR aA ea Ha P D X Xb (max z m) (max_lt za ma)
  have bA := ba.trans aA
  have mb := (le_max_right z m).trans_lt L
  have Db (x : O) (xT : x∈T) : addrOK R b (c x) := by
    have P : d x≤m := by
      have q : d x∈U := Finset.mem_image_of_mem _ xT
      unfold m
      split_ifs with h
      · exact Finset.le_max' U _ q
      · exact (h ⟨_,q⟩).elim
    have Q := P.trans_lt mb
    refine ⟨?_,(lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt Q),(C x xT).1.2.2⟩
    have S : s x<b := (le_max_left _ _).trans_lt Q
    unfold s at S
    cases h : (c x).j with
    | small q => simpa only [h,slotOK] using S
    | moving => trivial
    | endpoint => trivial
  let w := nuVal R b (b*ω)
  let g := fun x : O=>w+off R b (c x)
  have G (x : O) (xT : x∈T) : w≤g x ∧ g x≤crest R b :=
    ⟨le_self_add,(add_le_add_iff_left _).2 (off_le_endpoint hR bA eb (Db x xT))⟩
  have TT (x y : O) (xT : x∈T) (yT : y∈T) (xy : x<y) :
      g x<g y ∧ (R 1 x y ↔ R 1 (g x) (g y)) ∧ (R 2 x y ↔ R 2 (g x) (g y)) := by
    have A := C x xT
    have B := C y yT
    have o : off R a (c x)<off R a (c y) := (add_lt_add_iff_left v).1
      (A.2.trans_lt (xy.trans_eq B.2.symm))
    have aY : v+off R a (c y)∈blockJBar R a (a*ω) :=
      bar_down (cap_in_omega_phase_bar hR aA ea Ha) le_self_add
        (B.2.trans_le (Tb y yT).2)
    have bY : g y∈blockJBar R b (b*ω) :=
      bar_down (cap_in_omega_phase_bar hR bA eb Hb) (G y yT).1 (G y yT).2
    have J := marked_native_rebase hR aA bA ea eb Ha Hb A.1 (Db x xT) B.1 (Db y yT) o aY bY
    change (R 1 (v+off R a (c x)) (v+off R a (c y)) ↔ R 1 (g x) (g y)) ∧
      (R 2 (v+off R a (c x)) (v+off R a (c y)) ↔ R 2 (g x) (g y)) at J
    rw [A.2,B.2] at J
    exact ⟨(add_lt_add_iff_left _).2 ((off_lt hR aA bA ea eb A.1 (Db x xT) B.1 (Db y yT)).1 o),J⟩
  let j := fun y=>if y<v then f y else g y
  have jx (x : O) (xX : x∈X) : j x=f x := if_pos (Xb x xX).2
  have jt (x : O) (xT : x∈T) : j x=g x := if_neg (Tb x xT).1.not_gt
  have parts (y : O) (yY : y∈Y) : y∈X ∨ y∈T :=
    (lt_or_ge y v).imp (fun L=>Finset.mem_filter.2 ⟨yY,L⟩) (fun L=>Finset.mem_filter.2 ⟨yY,L⟩)
  refine ⟨b,(le_max_left z m).trans_lt L,ba,eb,Hb,Pb,j,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x xY y yY xy
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jx x xX,jx y yX]; exact FX.1 x xX y yX xy
    · rw [jx x xX,jt y yT]; exact (bX x xX).2.trans_le (G y yT).1
    · exact (xy.not_gt ((Xb y yX).2.trans_le (Tb x xT).1)).elim
    · rw [jt x xT,jt y yT]; exact (TT x y xT yT xy).1
  · intro x xY y yY r
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jx x xX,jx y yX]; exact (FX.2.1 x xX y yX).1 r
    · rw [jx x xX,jt y yT]
      have rr := (laws hR).between r (Xb x xX).2.le (Tb y yT).1
      exact (laws hR).trans ((gate x xX).1 rr)
        (nu_root_reaches_phase_tail hR bA eb Hb (G y yT).1 (G y yT).2)
    · exact (((Xb y yX).2.trans_le (Tb x xT).1).not_ge ((laws hR).le r)).elim
    · rw [jt x xT,jt y yT]
      rcases ((laws hR).le r).lt_or_eq with l|rfl
      · exact (TT x y xT yT l).2.1.1 r
      · exact (laws hR).refl _
  · intro x xY y yY r
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jx x xX,jx y yX]; exact (FX.2.2 x xX y yX).1 r
    · exact (noA x xX y (Tb y yT).1 r).elim
    · exact (((Xb y yX).2.trans_le (Tb x xT).1).not_ge ((laws hR).le (rows2_rows1 hR r))).elim
    · rw [jt x xT,jt y yT]
      rcases ((laws hR).le (rows2_rows1 hR r)).lt_or_eq with l|rfl
      · exact (TT x y xT yT l).2.2.1 r
      · exact rows_refl hR (by decide) (by decide) _
  · intro y yY
    rcases parts y yY with yX|yT
    · rw [jx y yX]
      exact ⟨(bX y yX).1,(bX y yX).2.le.trans le_self_add⟩
    · rw [jt y yT]
      obtain ⟨b1,bi⟩ := admissible_epsilon eb
      exact ⟨(nuVal_mem_nuSet hR b1 bA bi Hb).1.1.trans (G y yT).1,(G y yT).2⟩



  · intro y yY
    rcases parts y yY with yX|yT
    · rw [jx y yX]
      exact iff_of_false (Xb y yX).2.ne (bX y yX).2.ne
    · rw [jt y yT]
      have T := C y yT
      nth_rw 1 [←T.2]
      change v+off R a (c y)=v ↔ w+off R b (c y)=w
      nth_rw 2 [←add_zero v]
      nth_rw 2 [←add_zero w]
      rw [add_left_cancel_iff,add_left_cancel_iff,off_zero hR aA ea,off_zero hR bA eb]
      exact and_congr_left'
        (slot_eq (j:=.small 0) T.1.1 (Db y yT).1 (admissible_epsilon ea).1.pos (admissible_epsilon eb).1.pos)

#print axioms pinned_first_phase_crest_copy
end
end LogicUnity.CrossRepo.DotWilkenBridgePinnedPhase
