import LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseBar
import LogicUnity.CrossRepo.DotWilkenBridgeRootedCover
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryClosure

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseCut
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstPhaseBar DotWilkenBridgeMarkedRebase
open RnSerialCalibration (rows2_rows1 rows_refl)
noncomputable section
set_option maxHeartbeats 1200000

def crest (R : Rows) (a : O) : O := nuVal R a (a*ω)+kappaVal R a*(a+1)

theorem cap_in_omega_phase_bar {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a) :
    crest R a∈blockJBar R a (a*ω) := by
  have ap := (admissible_epsilon E).1.pos
  have L : a<a*ω := by simpa only [mul_one] using (mul_lt_mul_of_pos_left one_lt_omega0 ap)
  have M := width_of_moving_power hR aA E (L.trans_le H)
  have P : (ω:O)^(a+1)=a*ω := by rw [opow_add_one,E]
  by_cases t : a*ω<muVal R a
  · have I := successor_power_exact_width_nonterminal hR aA E (P.trans_lt t)
    rw [P,E,M] at I
    have R := nuWidth_endpoint hR aA E t
    rw [I,←add_assoc] at R
    unfold blockJBar
    rw [if_pos t]
    exact ⟨le_self_add,(lt_add_of_pos_right _ (native_kappa_gt_one hR aA E).pos).trans_eq R⟩
  · have ht := H.antisymm (not_lt.1 t)
    obtain ⟨r,_,R⟩ := successor_power_terminal_residue hR aA E (P.trans ht)
    rw [P,E,M] at R
    unfold blockJBar
    rw [if_neg t]
    exact ⟨le_self_add,le_self_add.trans_eq R.symm⟩

theorem cap_le_wall {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a) :
    crest R a≤lhVal a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  exact ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨a*ω,H,cap_in_omega_phase_bar hR aA E H⟩).2

theorem nu_root_reaches_phase_tail {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (E : (ω:O)^a=a) (H : a*ω≤muVal R a)
    (L : nuVal R a (a*ω)≤x) (U : x≤crest R a) :
    R 1 (nuVal R a (a*ω)) x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have V := nuVal_mem_nuSet hR a1 aA ai H
  have K := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aA ai V.1 V.2.1 V.2.2
  exact (laws hR).between K.1 L (U.trans (cap_le_wall hR aA E H))

/-- Copies of every finite subset up to the first full critical
block of the omega phase use a single, arbitrarily high donor. -/
theorem cofinal_copy_through_first_phase_crest {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (ea : (ω:O)^a=a) (Ha : a*ω≤muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b)
    (Y : Finset O) (Yb : ∀ y∈Y, kappaVal R a≤y ∧ y≤crest R a) (z : O) (za : z<a) :
    ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b ∧
      ∃ f : O→O, IsCovering R Y f ∧ ∀ y∈Y, kappaVal R b≤f y ∧ f y≤crest R b := by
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
  obtain ⟨b,L,ba,eb,Hb,f,FX,bX,gate,noA,noB⟩ :=
    cofinal_first_phase_transfer hR aA ea Ha D X Xb (max z m) (max_lt za ma)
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
  refine ⟨b,(le_max_left z m).trans_lt L,ba,eb,Hb,j,⟨?_,?_,?_⟩,?_⟩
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


/-- The cofinal bulk plus the entire first critical block
at the limit must fit strictly before the component wall. -/
theorem first_phase_crest_strict_if_cofinal_donors {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (ea : (ω:O)^a=a)
    (K : kappaVal R a=a) (Ha : a*ω≤muVal R a)
    (D : ∀ z<a, ∃ b, z<b ∧ b<a ∧ (ω:O)^b=b ∧ b*ω≤muVal R b) :
    crest R a<lhVal a := by
  have B := cap_le_wall hR aA ea Ha
  have C : crest R a+1<Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (B.trans_lt (lhVal_lt_coreBound aA))
  obtain ⟨a1,ai⟩ := admissible_epsilon ea
  have P := (nuVal_mem_nuSet hR a1 aA ai Ha).1.1
  rw [K] at P
  have Q : a≤crest R a+1 := P.trans (le_self_add.trans le_self_add)
  have r := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR aA ea K Q C
    (fun Y Ys=>by
      have Yb (y : O) (yY : y∈Y) : kappaVal R a≤y ∧ y≤crest R a :=
        ⟨K.trans_le (Ys y yY).1,Order.lt_add_one_iff.1 (Ys y yY).2⟩
      obtain ⟨b,_,ba,eb,Hb,f,F,G⟩ :=
        cofinal_copy_through_first_phase_crest hR aA ea Ha D Y Yb 0 a1.pos
      have W := lhVal_lt_kappaVal_of_lt hR ba aA
      rw [K] at W
      exact ⟨f,F,fun y hy=>(G y hy).2.trans_lt ((cap_le_wall hR (ba.trans aA) eb Hb).trans_lt W)⟩)
  have T : R 1 (kappaVal R a) (crest R a+1) := by rwa [K]
  exact (lt_add_one _).trans_le ((kappaVal_spec hR aA).2.1.2 T)

open DotWilkenBridgeTernaryLimit (native_ternary_limit_bounds)
open DotWilkenBridgeTernaryFinite (α finite_ternary_fixed native_finite_ternary_bracket)
open RnTernaryVeblen
local notation "τ" => phiOmega00

theorem ternary_crest_strict {R : Rows} (hR : presents (·≤2) false R) :
    crest R τ<lhVal τ := by
  have E := omega0_opow_phiOmega00
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one
    hR phiOmega00_le_valueIndex_chain2 E
  refine first_phase_crest_strict_if_cofinal_donors hR phiOmega00_lt_canonicalAnswer E K
    (native_ternary_limit_bounds hR).1 ?_
  intro z l
  have J : z<⨆ n : ℕ, sec n 0 := phiOmega00_eq_iSup ▸ l
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 J
  obtain ⟨k,h⟩ : ∃ k : ℕ,z<α k := by
    cases n with
    | zero =>
      rw [sec_zero_eq,RnTernaryVeblen.F,opow_zero] at N
      exact ⟨0,N.trans (admissible_epsilon (finite_ternary_fixed 0)).1⟩
    | succ k => exact ⟨k,N⟩
  exact ⟨α k,h,sec_lt_phiOmega00 (k+1),finite_ternary_fixed k,(native_finite_ternary_bracket hR k).1⟩

/-- If the native cutoff at the first ternary limit were still
only τ·ω, it must already have a strictly positive last
residual. The zero-residual stopping point is ruled out. -/
theorem ternary_extends_past_zero_residue {R : Rows} (hR : presents (·≤2) false R) :
    τ*ω<muVal R τ ∨ ∃ r, 0<r ∧ r<kappaVal R τ ∧ lhVal τ=crest R τ+r := by
  rcases (native_ternary_limit_bounds hR).1.lt_or_eq with L|E
  · exact Or.inl L
  · have H := omega0_opow_phiOmega00
    have P : (ω:O)^(τ+1)=τ*ω := by rw [opow_add_one,H]
    obtain ⟨r,rb,W⟩ := successor_power_terminal_residue hR phiOmega00_lt_canonicalAnswer H (P.trans E)
    rw [P,H,width_of_moving_power hR phiOmega00_lt_canonicalAnswer H (by
      have L : τ<τ*ω := by simpa only [mul_one] using
        (mul_lt_mul_of_pos_left one_lt_omega0 (admissible_epsilon H).1.pos)
      exact L.trans_eq E)] at W
    have Q : lhVal τ=crest R τ+r := W
    have rp : 0<r := pos_iff_ne_zero.2 (fun Z=> (ternary_crest_strict hR).ne'
      (by rwa [Z,add_zero] at Q))
    exact Or.inr ⟨r,rp,rb,Q⟩

#print axioms first_phase_crest_strict_if_cofinal_donors
#print axioms ternary_crest_strict
#print axioms ternary_extends_past_zero_residue
end
end LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseCut
