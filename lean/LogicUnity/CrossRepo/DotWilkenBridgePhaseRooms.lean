import LogicUnity.CrossRepo.DotWilkenBridgePinnedPhase

namespace LogicUnity.CrossRepo.DotWilkenBridgePhaseRooms
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRecurrence RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstPhaseBar DotWilkenBridgeMarkedRebase DotWilkenBridgeFirstPhaseCut
open DotWilkenBridgePinnedPhase DotWilkenBridgeBarAssembly
open RnSerialCalibration (rows2_rows1 rows_refl)
open RnCarlson2016Part1Sec2 (div_rem_unique)
noncomputable section
set_option maxHeartbeats 1350000

def Room (R : Rows) (a r : O) : Prop :=
  r<kappaVal R a ∧ crest R a+r∈blockJBar R a (a*ω)

theorem zero_room {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a) :
    Room R a 0 := by
  refine ⟨(native_kappa_gt_one hR aA E).pos,?_⟩
  rw [add_zero]
  exact cap_in_omega_phase_bar hR aA E H

theorem room_wall {R : Rows} (hR : presents (·≤2) false R)
    {a s : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a) (S : Room R a s) :
    crest R a+s≤lhVal a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  exact ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨a*ω,H,S.2⟩).2

theorem nonterminal_room {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω<muVal R a) (L : r<kappaVal R a) :
    Room R a r := by
  have ap := (admissible_epsilon E).1.pos
  have Q : a<a*ω := by
    simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
  have M := width_of_moving_power hR aA E (Q.trans H)
  have P : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  have I := successor_power_exact_width_nonterminal hR aA E (P.trans_lt H)
  rw [P,E,M] at I
  have R' := nuWidth_endpoint hR aA E H
  rw [I,←add_assoc] at R'
  refine ⟨L,?_⟩
  unfold blockJBar
  rw [if_pos H]
  exact ⟨le_self_add.trans le_self_add,((add_lt_add_iff_left _).2 L).trans_eq R'⟩

theorem room_of_wall {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (rk : r<kappaVal R a) (W : crest R a+r≤lhVal a) : Room R a r := by
  by_cases P : a*ω<muVal R a
  · exact nonterminal_room hR aA E P rk
  · refine ⟨rk,?_⟩
    unfold blockJBar
    rw [if_neg P]
    exact ⟨le_self_add.trans le_self_add,W⟩

theorem room_of_succLimit {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (rk : r<kappaVal R a) (lim : Order.IsSuccLimit r) (Q : ∀ s<r, Room R a s) :
    Room R a r := by
  refine room_of_wall hR aA E H rk ?_
  rw [(Ordinal.isNormal_add_right (crest R a)).apply_of_isSuccLimit lim]
  exact Ordinal.iSup_le (fun s => room_wall hR aA E H (Q s.1 s.2))

theorem crest_cross_residue {R : Rows} (hR : presents (·≤2) false R)
    {a x r : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (S : Room R a r) (rp : 0<r) (lo : nuVal R a (a*ω)≤x)
    (hi : x≤crest R a) :
    (R 1 x (crest R a+r) ↔ x=nuVal R a (a*ω)) ∧ ¬R 2 x (crest R a+r) := by
  let v := nuVal R a (a*ω)
  let k := kappaVal R a
  let u := x-v
  have U : v+u=x := Ordinal.add_sub_cancel_of_le lo
  have Y : crest R a+r=v+(k*(a+1)+r) := add_assoc _ _ _
  have L : u≤k*(a+1) := (add_le_add_iff_left v).1 (U.trans_le hi)
  have qLt : u<k*(a+1)+r := L.trans_lt (lt_add_of_pos_right _ rp)
  have Z : v+(k*(a+1)+r)∈blockJBar R a (a*ω) := Y ▸ S.2
  have M := native_offset_comparison hR aA E H qLt Z
  dsimp only at M
  have C := div_rem_unique S.1 (rfl : k*(a+1)+r=k*(a+1)+r)
  have C2 : (k*(a+1)+r)%k=r := C.2.symm
  rw [C.1.symm,C2,U,←Y] at M
  by_cases uz : u=0
  · have xv : x=v := by simpa only [uz,add_zero] using U.symm
    simp only [uz,if_pos] at M
    exact ⟨M.1.trans (iff_of_true trivial xv),fun h=>rp.ne' (M.2.1 h)⟩
  · have xv : x≠v := fun e=>uz (Ordinal.sub_eq_zero_iff_le.2 e.le)
    simp only [uz,if_false] at M
    have W := first_relative_cycle_wall E
    have kp := (native_kappa_gt_one hR aA E).pos
    have qi : u/k≤a+1 := by
      by_contra! N
      exact L.not_gt (((Ordinal.isNormal_mul_right kp).strictMono N).trans_le
        (show k*(u/k)≤u from le_self_add.trans_eq (Ordinal.div_add_mod u k)))
    by_cases rem : u%kappaVal R a=0
    · simp only [rem,if_pos] at M
      have Z' : ¬ DotAnswerCoreWall.rel1 a (a*(u/k)) (a*(a+1)+kIndex r) := by
        intro t
        exact W _ (mul_le_mul_right qi _) _
          (lt_add_of_pos_right _ (pos_iff_ne_zero.2
            (fun z=>rp.ne' (kIndex_eq_zero_iff.1 z)))) t
      exact ⟨iff_of_false (fun t=>Z' (M.1.1 t)) xv,fun t=>rp.ne' (M.2.1 t).1⟩
    · simp only [rem,if_false] at M
      have N : u/k≠a+1 := by
        intro t
        have e := Ordinal.div_add_mod u k
        rw [t] at e
        exact ((lt_add_of_pos_right _ (pos_iff_ne_zero.2 rem)).trans_eq e).not_ge L
      exact ⟨iff_of_false (fun t=>N (M.1.1 t).1) xv,fun t=>N (M.2.1 t).1⟩

theorem inside_last_residual {R : Rows} (hR : presents (·≤2) false R)
    {a r s : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (p : 0<r) (rs : r≤s) (sk : s≤kappaVal R a) :
    (R 1 (crest R a+r) (crest R a+s) ↔ R 1 r s) ∧
    (R 2 (crest R a+r) (crest R a+s) ↔ R 2 r s) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 aA ai H
  have d : kappaVal R a∣crest R a := dvd_add V.2.1 (dvd_mul_right _ _)
  obtain ⟨q,Q⟩ := d
  rw [Q]
  exact smallInterval_recurrence hR a1 aA ai q r s p rs sk


theorem smaller_room {R : Rows} {a r t : O} (S : Room R a r) (T : t≤r) :
    Room R a t := by
  refine ⟨T.trans_lt S.1,?_⟩
  exact bar_down S.2 (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 T)

theorem earlier_crosses_no_row_two {R : Rows} (hR : presents (·≤2) false R)
    {a x y : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (l : kappaVal R a≤x) (u : x<nuVal R a (a*ω)) (Y : nuVal R a (a*ω)≤y) :
    ¬R 2 x y := by
  obtain ⟨d,D,B,p⟩ := phase_datum_repr hR aA E H l u
  have J := phase_cap_exact hR aA E H D.1
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have m := phase_lt_mul_omega a1.pos D.1
  have s : outerVal a d.u+1≤a*ω := Order.add_one_le_of_lt m
  have next := (nuVal_le_nuVal_iff hR a1 aA ai (s.trans H) H).2 s
  have lx : x<nuVal R a (outerVal a d.u+1) := p ▸ ((add_lt_add_iff_left _).2 B).trans_eq J
  exact row_two_never_crosses_bar hR aA E (m.trans_le H) lx (next.trans Y)

theorem room_prefix_cover {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a) (S : Room R a r)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ Room R b r)
    (Y : Finset O) (Yb : ∀ y∈Y,kappaVal R a≤y ∧ y≤crest R a+r) :
    ∃ b, b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ Room R b r ∧
      ∃ f : O→O, IsCovering R Y f ∧ ∀ y∈Y, f y≤crest R b+r := by
  let v := nuVal R a (a*ω)
  let X := insert v (Y.filter (·≤crest R a))
  let T := Y.filter (fun y=>crest R a<y)
  have ap := (admissible_epsilon E).1.pos
  have vb : kappaVal R a≤v := (nuVal_mem_nuSet hR (admissible_epsilon E).1
    aA (admissible_epsilon E).2 H).1.1
  have XB (x : O) (xX : x∈X) : kappaVal R a≤x ∧ x≤crest R a := by
    rcases Finset.mem_insert.1 xX with rfl|H
    · exact ⟨vb,le_self_add⟩
    · exact ⟨(Yb x (Finset.mem_filter.1 H).1).1,(Finset.mem_filter.1 H).2⟩
  have TB (y : O) (yT : y∈T) : crest R a<y ∧ y≤crest R a+r :=
    ⟨(Finset.mem_filter.1 yT).2,(Yb _ (Finset.mem_filter.1 yT).1).2⟩
  have inX (y : O) (yY : y∈Y) (hy : y≤crest R a) : y∈X :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨yY,hy⟩)
  have vX : v∈X := Finset.mem_insert_self .. 
  obtain ⟨b,_,ba,eb,Hb,Sb,f,F,FB,pin⟩ :=
    pinned_first_phase_crest_copy hR aA E H (fun b=>Room R b r) D X XB 0 ap
  let w := nuVal R b (b*ω)
  have bA := ba.trans aA
  have pV : f v=w := (pin v vX).1 rfl
  let u := fun y=>y-crest R a
  let g := fun y=>crest R b+u y
  let j := fun y=>if y≤crest R a then f y else g y
  have jX (x : O) (xX : x∈X) : j x=f x := if_pos (XB x xX).2
  have jT (y : O) (yT : y∈T) : j y=g y := if_neg (TB y yT).1.not_ge
  have UP (y : O) (yT : y∈T) : crest R a+u y=y := Ordinal.add_sub_cancel_of_le (TB y yT).1.le
  have U (y : O) (yT : y∈T) : 0<u y ∧ u y≤r := by
    have c := (TB y yT)
    constructor
    · apply pos_iff_ne_zero.2
      intro h
      exact c.1.ne (by simpa only [h,add_zero] using (UP y yT))
    · exact (add_le_add_iff_left _).1 ((UP y yT).trans_le c.2)
  have glow (y : O) (yT : y∈T) : crest R b < g y := lt_add_of_pos_right _ (U y yT).1
  have ghigh (y : O) (yT : y∈T) : g y≤crest R b+r := (add_le_add_iff_left _).2 (U y yT).2
  have parts (y : O) (yY : y∈Y) : y∈X ∨ y∈T :=
    (le_or_gt y (crest R a)).imp (inX y yY) (fun h=>Finset.mem_filter.2 ⟨yY,h⟩)
  have ltU (x y : O) (xT : x∈T) (yT : y∈T) (xy : x<y) : u x<u y :=
    (add_lt_add_iff_left _).1 ((UP x xT).trans_lt (xy.trans_eq (UP y yT).symm))
  have cross1 (x y : O) (xX : x∈X) (yT : y∈T) (rr : R 1 x y) : R 1 (f x) (g y) := by
    have ry : Room R a (u y) := smaller_room S (U y yT).2
    have rb := smaller_room Sb (U y yT).2
    have xV : R 1 x v := by
      rcases le_or_gt x v with l|l
      · exact (laws hR).between rr l (le_self_add.trans (TB y yT).1.le)
      · have T := (crest_cross_residue hR aA E H ry (U y yT).1 l.le (XB x xX).2).1
        rw [UP y yT] at T
        exact (l.ne' (T.1 rr)).elim
    have R' : R 1 w (g y) := by
      obtain ⟨b1,bi⟩ := admissible_epsilon eb
      have V := nuVal_mem_nuSet hR b1 bA bi Hb
      have W := isLh_rowOne_eq_lhVal_of_dvd_min2 hR b1 bA bi V.1 V.2.1 V.2.2
      exact (laws hR).between W.1 (le_self_add.trans (glow y yT).le) (room_wall hR bA eb Hb rb)
    exact (laws hR).trans (pV ▸ F.2.1 x xX v vX xV) R'
  have cross2 (x y : O) (xX : x∈X) (yT : y∈T) : ¬R 2 x y := by
    have ry : Room R a (u y) := smaller_room S (U y yT).2
    rcases lt_or_ge x v with l|l
    · exact earlier_crosses_no_row_two hR aA E H (XB x xX).1 l
        (le_self_add.trans (TB y yT).1.le)
    · have T := (crest_cross_residue hR aA E H ry (U y yT).1 l (XB x xX).2).2
      rwa [UP y yT] at T
  refine ⟨b,ba,eb,Hb,Sb,j,⟨?_,?_,?_⟩,?_⟩
  · intro x xY y yY xy
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact F.1 x xX y yX xy
    · rw [jX x xX,jT y yT]; exact (FB x xX).2.trans_lt (glow y yT)
    · exact (xy.not_gt ((XB y yX).2.trans_lt (TB x xT).1)).elim
    · rw [jT x xT,jT y yT]; exact (add_lt_add_iff_left _).2 (ltU x y xT yT xy)
  · intro x xY y yY rr
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact F.2.1 x xX y yX rr
    · rw [jX x xX,jT y yT]; exact cross1 x y xX yT rr
    · exact (((XB y yX).2.trans_lt (TB x xT).1).not_ge ((laws hR).le rr)).elim
    · rw [jT x xT,jT y yT]
      rcases ((laws hR).le rr).lt_or_eq with l|rfl
      · have M := (ltU x y xT yT l).le
        have a := inside_last_residual hR aA E H (U x xT).1 M ((U y yT).2.trans S.1.le)
        have b := inside_last_residual hR bA eb Hb (U x xT).1 M ((U y yT).2.trans Sb.1.le)
        rw [UP x xT,UP y yT] at a
        exact b.1.2 (a.1.1 rr)
      · exact (laws hR).refl _
  · intro x xY y yY rr
    rcases parts x xY with xX|xT <;> rcases parts y yY with yX|yT
    · rw [jX x xX,jX y yX]; exact F.2.2 x xX y yX rr
    · exact (cross2 x y xX yT rr).elim
    · exact (((XB y yX).2.trans_lt (TB x xT).1).not_ge ((laws hR).le (rows2_rows1 hR rr))).elim
    · rw [jT x xT,jT y yT]
      rcases ((laws hR).le (rows2_rows1 hR rr)).lt_or_eq with l|rfl
      · have M := (ltU x y xT yT l).le
        have a := inside_last_residual hR aA E H (U x xT).1 M ((U y yT).2.trans S.1.le)
        have b := inside_last_residual hR bA eb Hb (U x xT).1 M ((U y yT).2.trans Sb.1.le)
        rw [UP x xT,UP y yT] at a
        exact b.2.2 (a.2.1 rr)
      · exact rows_refl hR (by decide) (by decide) _
  · intro y yY
    rcases parts y yY with yX|yT
    · rw [jX y yX]; exact (FB y yX).2.trans le_self_add
    · rw [jT y yT]; exact ghigh y yT


theorem room_succ_of_cofinal_room {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (H : a*ω≤muVal R a) (S : Room R a r)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧ Room R b r) :
    Room R a (r+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have rp : r<a := S.1.trans_eq K
  have lim : Order.IsSuccLimit a := E ▸ isSuccLimit_omega0_opow a1.pos
  have rk : r+1<kappaVal R a := (lim.add_one_lt rp).trans_eq K.symm
  refine room_of_wall hR aA E H rk ?_
  let c := crest R a+r
  have W : c≤lhVal a := room_wall hR aA E H S
  have C : c+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (W.trans_lt (lhVal_lt_coreBound aA))
  have base := (nuVal_mem_nuSet hR a1 aA ai H).1.1
  rw [K] at base
  have L : a≤c+1 := base.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have R' := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA E K L C
    (fun F Fz=>by
      have B (x : O) (xF : x∈F) : kappaVal R a≤x ∧ x≤crest R a+r :=
        ⟨K.trans_le (Fz x xF).1,Order.lt_add_one_iff.1 (Fz x xF).2⟩
      obtain ⟨b,ba,be,Hb,Sb,f,F',fb⟩ := room_prefix_cover hR aA E H S D F B
      have top := room_wall hR (ba.trans aA) be Hb Sb
      have lt := lhVal_lt_kappaVal_of_lt hR ba aA
      rw [K] at lt
      exact ⟨f,F',fun x hx=>(fb x hx).trans_lt (top.trans_lt lt)⟩)
  have t : R 1 (kappaVal R a) (c+1) := by rwa [K]
  rw [←add_assoc]
  exact (kappaVal_spec hR aA).2.1.2 t

#print axioms crest_cross_residue
#print axioms room_prefix_cover
#print axioms room_succ_of_cofinal_room
end
end LogicUnity.CrossRepo.DotWilkenBridgePhaseRooms
