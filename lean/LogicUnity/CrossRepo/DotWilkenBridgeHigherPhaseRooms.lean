import LogicUnity.CrossRepo.DotWilkenBridgeHigherPhaseBar

namespace LogicUnity.CrossRepo.DotWilkenBridgeHigherPhaseRooms
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeHigherPhaseBar DotWilkenBridgeNativeRepeating
open DotWilkenBridgeRepeatingCriticalTransport (GridMark gridOK gridIndex)
open DotWilkenBridgeMarkedRebase (Slot)
open RnSerialCalibration (rows2_rows1 rows_refl)
noncomputable section
set_option maxHeartbeats 1350000

def crest (R : Rows) (a n : O) : O :=
  nuVal R a (phase a (n+1))+kappaVal R a*(a+n+1)

def Room (R : Rows) (a n r : O) : Prop :=
  r<kappaVal R a ∧ crest R a n+r∈blockJBar R a (phase a (n+1))

theorem phase_as_power_of_epsilon {a η : O} (E : (ω:O)^a=a) :
    phase a η=(ω:O)^(a+η) := by rw [opow_add,E]; rfl

theorem exponent_in_repeating_corridor {a n : O} (E : (ω:O)^a=a) (Q : n+1<a) :
    a+n+1<a*ω := by
  have T : a+n+1<a+a := by
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 Q
  have Z : a+a=a*(2:O) := by rw [←one_add_one_eq_two,mul_add,mul_one]
  exact T.trans_le (Z.trans_le (mul_le_mul_right (natCast_lt_omega0 2).le a))

theorem phase_crest_gate_exact {R : Rows} (hR : presents (·≤2) false R) {a n : O}
    (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (H : phase a (n+1)<muVal R a) :
    crest R a n+kappaVal R a=nuVal R a (phase a (n+1)+1) := by
  have Eq := phase_as_power_of_epsilon (η:=n+1) E
  rw [←add_assoc] at Eq
  have M := successor_power_exact_width_nonterminal hR aA E (Eq.symm.trans_lt H)
  have J := exponent_in_repeating_corridor E N
  have P := width_of_folded_power hR aA E ((lt_add_one _).trans J)
    (((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one (a+n))).trans_eq Eq.symm |>.trans H)
  rw [←Eq,P] at M
  have W := nuWidth_endpoint hR aA E H
  rw [M,←add_assoc] at W
  exact W

theorem phase_terminal_wall_residue {R : Rows} (hR : presents (·≤2) false R) {a n : O}
    (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (H : phase a (n+1)=muVal R a) :
    ∃ r<kappaVal R a, lhVal a=crest R a n+r := by
  have Eq := phase_as_power_of_epsilon (η:=n+1) E
  rw [←add_assoc] at Eq
  obtain ⟨r,rb,W⟩ := successor_power_terminal_residue hR aA E (Eq.symm.trans H)
  have J := exponent_in_repeating_corridor E N
  have P := width_of_folded_power hR aA E ((lt_add_one _).trans J)
    (((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one (a+n))).trans_eq (Eq.symm.trans H))
  rw [←Eq,P] at W
  exact ⟨r,rb,W⟩

theorem wall_of_room {R : Rows} (hR : presents (·≤2) false R)
    {a n r : O} (aA : a<A) (E : (ω:O)^a=a) (H : phase a (n+1)≤muVal R a)
    (Rr : Room R a n r) : crest R a n+r≤lhVal a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  exact ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨phase a (n+1),H,Rr.2⟩).2

theorem room_of_wall {R : Rows} (hR : presents (·≤2) false R) {a n r : O}
    (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (H : phase a (n+1)≤muVal R a)
    (rk : r<kappaVal R a) (F : crest R a n+r≤lhVal a) :
    Room R a n r := by
  refine ⟨rk,?_⟩
  unfold blockJBar
  by_cases t : phase a (n+1)<muVal R a
  · rw [if_pos t]
    exact ⟨le_self_add.trans le_self_add,((add_lt_add_iff_left _).2 rk).trans_eq
      (phase_crest_gate_exact hR aA E N t)⟩
  · rw [if_neg t]
    exact ⟨le_self_add.trans le_self_add,F⟩

theorem zero_room {R : Rows} (hR : presents (·≤2) false R) {a n : O}
    (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (H : phase a (n+1)≤muVal R a) :
    Room R a n 0 := by
  refine room_of_wall hR aA E N H (native_kappa_gt_one hR aA E).pos ?_
  rw [add_zero]
  rcases H.lt_or_eq with l|eq
  · obtain ⟨a1,ai⟩ := admissible_epsilon E
    have V := (nuVal_mem_nuSet hR a1 aA ai (Order.add_one_le_of_lt l)).1.2
    exact le_self_add.trans_eq (phase_crest_gate_exact hR aA E N l) |>.trans V
  · obtain ⟨s,sk,S⟩ := phase_terminal_wall_residue hR aA E N eq
    exact le_self_add.trans_eq S.symm

theorem room_of_limit {R : Rows} (hR : presents (·≤2) false R) {a n r : O}
    (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (H : phase a (n+1)≤muVal R a)
    (rk : r<kappaVal R a) (L : Order.IsSuccLimit r) (P : ∀ s<r, Room R a n s) :
    Room R a n r := by
  refine room_of_wall hR aA E N H rk ?_
  rw [(Ordinal.isNormal_add_right (crest R a n)).apply_of_isSuccLimit L]
  exact Ordinal.iSup_le (fun s=>wall_of_room hR aA E H (P s.1 s.2))

theorem terminal_mark_valid {a n : O} (E : (ω:O)^a=a) (Q : n+1<a) :
    gridOK a ⟨1,.small ((n+1)-1)⟩ :=
  ⟨(Ordinal.sub_le_self _ _).trans_lt Q,fun h=>Slot.noConfusion h⟩

theorem terminal_mark_value (a n : O) :
    gridIndex a ⟨1,.small ((n+1)-1)⟩=a+n+1 := by
  simp only [gridIndex,Nat.cast_one,mul_one,DotWilkenBridgeMarkedRebase.slot,add_assoc]
  exact congrArg (a+·) (Ordinal.add_sub_cancel_of_le (le_add_self : (1:O)≤n+1))


theorem higher_room_prefix_cover {R : Rows} (hR : presents (·≤2) false R)
    {a n r : O} (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a)
    (H : phase a (n+1)≤muVal R a) (S : Room R a n r)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ phase b (n+1)≤muVal R b ∧ Room R b n r)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y≤crest R a n+r) :
    ∃ b, b<a ∧ (ω:O)^b=b ∧ phase b (n+1)≤muVal R b ∧ Room R b n r ∧
      ∃ f : O→O, IsCovering R Y f ∧ ∀ y∈Y, f y≤crest R b n+r := by
  let η := n+1
  let v := nuVal R a (phase a η)
  let k := kappaVal R a
  let X := Y.filter (·<v)
  let T := Y.filter (v≤·)
  have aκ := (native_kappa_gt_one hR aA E).pos
  have a1 := (admissible_epsilon E).1
  have Xb (y : O) (yX : y∈X) : kappaVal R a≤y ∧ y<v :=
    ⟨(Yb y (Finset.mem_filter.1 yX).1).1,(Finset.mem_filter.1 yX).2⟩
  have Tb (y : O) (yT : y∈T) : v≤y ∧ y≤crest R a n+r :=
    ⟨(Finset.mem_filter.1 yT).2,(Yb y (Finset.mem_filter.1 yT).1).2⟩
  let gT : GridMark := ⟨1,.small ((n+1)-1)⟩
  let dT : RepeatAddr := ⟨gT,r⟩
  have aa : repeatOK R a dT := ⟨terminal_mark_valid E N,S.1⟩
  have val_eq (c : O) : nuVal R c (phase c η)+repeatOff R c dT=crest R c n+r := by
    change nuVal R c (phase c (n+1))+(kappaVal R c*gridIndex c gT+r)=_
    rw [terminal_mark_value,←add_assoc]
    rfl
  have ba0 : repeatOff R a dT<k*(a*ω) := by
    change k*gridIndex a gT+r<k*(a*ω)
    rw [terminal_mark_value]
    exact (DotWilkenBridgeCycleTransport.cell_order (s:=0) aκ
      (exponent_in_repeating_corridor E N) S.1).trans_eq (add_zero _)
  have Rep (x : O) (xT : x∈T) : ∃ d : RepeatAddr, repeatOK R a d ∧ v+repeatOff R a d=x := by
    have Eq := Ordinal.add_sub_cancel_of_le (Tb x xT).1
    have L : x-v≤repeatOff R a dT := (add_le_add_iff_left v).1 (Eq.trans_le ((Tb x xT).2.trans_eq (val_eq a).symm))
    obtain ⟨d,P,Q⟩ := repeat_off_encode hR aA E (L.trans_lt ba0)
    exact ⟨d,P,(congrArg (v+·) Q).trans Eq⟩
  let c := fun x : O=>if h : x∈T then (Rep x h).choose else dT
  have C (x : O) (xT : x∈T) : repeatOK R a (c x) ∧ v+repeatOff R a (c x)=x := by
    simp only [c,dif_pos xT]; exact (Rep x xT).choose_spec
  let inner := fun x : O=>match (c x).g.j with | .small s=>s | _=>0
  let weight := fun x : O=>max (inner x) (kIndex (c x).r)
  let U := T.image weight
  let m := if P : U.Nonempty then U.max' P else 0
  have wa (x : O) (xT : x∈T) : weight x<a := by
    have X := (C x xT).1
    refine max_lt ?_ ((lt_kappaVal_iff_kIndex_lt hR aA).1 X.2)
    have J := X.1.1
    unfold inner
    cases e : (c x).g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using J
    | moving => exact a1.pos
    | endpoint => exact a1.pos
  have ma : m<a := by
    unfold m
    split_ifs with P
    · obtain ⟨x,xT,Q⟩ := Finset.mem_image.1 (Finset.max'_mem U P)
      rw [←Q]; exact wa x xT
    · exact a1.pos
  obtain ⟨b,mb,ba,Nb,F,Hb,Sb,f,FX,FB,gate,noA,noB⟩ :=
    cofinal_higher_phase_transfer_where hR aA E N H (fun b=>Room R b n r) D X Xb m ma
  let w := nuVal R b (phase b (n+1))
  have bA := ba.trans aA
  have bb : repeatOK R b dT := ⟨terminal_mark_valid F Nb,Sb.1⟩
  have B (x : O) (xT : x∈T) : repeatOK R b (c x) := by
    have wb : weight x<b := by
      have wIn : weight x∈U := Finset.mem_image_of_mem _ xT
      have L : weight x≤m := by
        unfold m
        split_ifs with P
        · exact Finset.le_max' U _ wIn
        · exact (P ⟨_,wIn⟩).elim
      exact L.trans_lt mb
    have X' := (C x xT).1
    refine ⟨⟨?_,X'.1.2⟩,(lt_kappaVal_iff_kIndex_lt hR bA).2 ((le_max_right _ _).trans_lt wb)⟩
    have J : inner x<b := (le_max_left _ _).trans_lt wb
    unfold inner at J
    cases e : (c x).g.j with
    | small q => simpa only [e,DotWilkenBridgeMarkedRebase.slotOK] using J
    | moving => trivial
    | endpoint => trivial
  let g := fun x=>w+repeatOff R b (c x)
  have G (x : O) (xT : x∈T) : w≤g x ∧ g x≤crest R b n+r := by
    have X' := C x xT
    have Z := repeat_off_lt hR aA bA E F aa bb X'.1 (B x xT)
    have L : repeatOff R a (c x)≤repeatOff R a dT := (add_le_add_iff_left v).1
      (X'.2.trans_le ((Tb x xT).2.trans_eq (val_eq a).symm))
    exact ⟨le_self_add,((add_le_add_iff_left _).2 (not_lt.1 (fun h=>L.not_gt (Z.2 h)))).trans_eq (val_eq b)⟩
  have TT (x y : O) (xT : x∈T) (yT : y∈T) (xy : x<y) :
      g x<g y ∧ (R 1 x y ↔ R 1 (g x) (g y)) ∧ (R 2 x y ↔ R 2 (g x) (g y)) := by
    have X' := C x xT
    have Y' := C y yT
    have L : repeatOff R a (c x)<repeatOff R a (c y) := (add_lt_add_iff_left v).1
      (X'.2.trans_lt (xy.trans_eq Y'.2.symm))
    have aY : v+repeatOff R a (c y)∈blockJBar R a (phase a η) :=
      bar_down S.2 le_self_add (Y'.2.trans_le (Tb y yT).2)
    have bY : g y∈blockJBar R b (phase b η) := bar_down Sb.2 (G y yT).1 (G y yT).2
    have P := native_repeating_rebase hR aA bA E F H Hb X'.1 (B x xT) Y'.1 (B y yT) L aY bY
    change (R 1 (v+repeatOff R a (c x)) (v+repeatOff R a (c y)) ↔ R 1 (g x) (g y)) ∧
      (R 2 (v+repeatOff R a (c x)) (v+repeatOff R a (c y)) ↔ R 2 (g x) (g y)) at P
    rw [X'.2,Y'.2] at P
    exact ⟨(add_lt_add_iff_left _).2 ((repeat_off_lt hR aA bA E F X'.1 (B x xT) Y'.1 (B y yT)).1 L),P⟩
  let j := fun y=>if y<v then f y else g y
  have jX (x : O) (xX : x∈X) : j x=f x := if_pos (Xb x xX).2
  have jT (y : O) (yT : y∈T) : j y=g y := if_neg (Tb y yT).1.not_gt
  have parts (y : O) (yY : y∈Y) : y∈X ∨ y∈T :=
    (lt_or_ge y v).imp (fun x=>Finset.mem_filter.2 ⟨yY,x⟩) (fun x=>Finset.mem_filter.2 ⟨yY,x⟩)
  have fromRoot (y : O) (yT : y∈T) : R 1 w (g y) := by
    obtain ⟨b1,bi⟩ := admissible_epsilon F
    have V := nuVal_mem_nuSet hR b1 bA bi Hb
    have W := isLh_rowOne_eq_lhVal_of_dvd_min2 hR b1 bA bi V.1 V.2.1 V.2.2
    exact (laws hR).between W.1 (G y yT).1 ((G y yT).2.trans (wall_of_room hR bA F Hb Sb))
  refine ⟨b,ba,F,Hb,Sb,j,⟨?_,?_,?_⟩,?_⟩
  · intro x xY y yY xy
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact FX.1 x xX y yX xy
    · rw [jX x xX,jT y yT]; exact (FB x xX).2.trans_le (G y yT).1
    · exact (xy.not_gt ((Xb y yX).2.trans_le (Tb x xT).1)).elim
    · rw [jT x xT,jT y yT]; exact (TT x y xT yT xy).1
  · intro x xY y yY rr
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact (FX.2.1 x xX y yX).1 rr
    · rw [jX x xX,jT y yT]
      exact (laws hR).trans ((gate x xX).1 ((laws hR).between rr (Xb x xX).2.le (Tb y yT).1))
        (fromRoot y yT)
    · exact (((Xb y yX).2.trans_le (Tb x xT).1).not_ge ((laws hR).le rr)).elim
    · rw [jT x xT,jT y yT]
      rcases ((laws hR).le rr).lt_or_eq with l|rfl
      · exact (TT x y xT yT l).2.1.1 rr
      · exact (laws hR).refl _
  · intro x xY y yY rr
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact (FX.2.2 x xX y yX).1 rr
    · exact (noA x xX y (Tb y yT).1 rr).elim
    · exact (((Xb y yX).2.trans_le (Tb x xT).1).not_ge ((laws hR).le (rows2_rows1 hR rr))).elim
    · rw [jT x xT,jT y yT]
      rcases ((laws hR).le (rows2_rows1 hR rr)).lt_or_eq with l|rfl
      · exact (TT x y xT yT l).2.2.1 rr
      · exact rows_refl hR (by decide) (by decide) _
  · intro y yY
    rcases parts y yY with yX|yT
    · rw [jX y yX]
      have L : w≤crest R b n+r := le_self_add.trans le_self_add
      exact (FB y yX).2.le.trans L
    · rw [jT y yT]; exact (G y yT).2


theorem higher_room_succ_of_cofinal {R : Rows} (hR : presents (·≤2) false R)
    {a n r : O} (aA : a<A) (E : (ω:O)^a=a) (N : n+1<a) (K : kappaVal R a=a)
    (H : phase a (n+1)≤muVal R a) (S : Room R a n r)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ phase b (n+1)≤muVal R b ∧ Room R b n r) :
    Room R a n (r+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have rp : r<a := S.1.trans_eq K
  have lim : Order.IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have rk : r+1<kappaVal R a := (lim.add_one_lt rp).trans_eq K.symm
  refine room_of_wall hR aA E N H rk ?_
  let c := crest R a n+r
  have W : c≤lhVal a := wall_of_room hR aA E H S
  have C : c+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (W.trans_lt (lhVal_lt_coreBound aA))
  have base := (nuVal_mem_nuSet hR a1 aA ai H).1.1
  rw [K] at base
  have L : a≤c+1 := base.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have R' := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C
    (fun F Fz=>by
      have B (x : O) (xF : x∈F) : kappaVal R a≤x ∧ x≤crest R a n+r :=
        ⟨K.trans_le (Fz x xF).1,Order.lt_add_one_iff.1 (Fz x xF).2⟩
      obtain ⟨b,ba,be,Hb,Sb,f,F',fb⟩ := higher_room_prefix_cover hR aA E N H S D F B
      have top := wall_of_room hR (ba.trans aA) be Hb Sb
      have lt := lhVal_lt_kappaVal_of_lt hR ba aA
      rw [K] at lt
      exact ⟨f,F',fun x hx=>(fb x hx).trans_lt (top.trans_lt lt)⟩)
  have t : R 1 (kappaVal R a) (c+1) := by rwa [K]
  rw [←add_assoc]
  exact (kappaVal_spec hR aA).2.1.2 t

#print axioms phase_crest_gate_exact
#print axioms phase_terminal_wall_residue
#print axioms higher_room_prefix_cover
#print axioms higher_room_succ_of_cofinal
end
end LogicUnity.CrossRepo.DotWilkenBridgeHigherPhaseRooms
