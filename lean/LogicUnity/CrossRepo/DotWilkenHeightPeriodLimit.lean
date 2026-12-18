import LogicUnity.CrossRepo.DotWilkenHeightCycleChainBarrier

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl admissible_epsilon)
open RnKappaIndex (Wall Min1 IsLh)
open RnCarlson2016Part1Sec2

theorem relative_cover_output_shift {ρ d : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) {X : Set O} {g : O→O}
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X g) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X (fun z=>d+g z) := by
  have R := relative_grid_restart p D W
  refine ⟨G.1,⟨?_,?_⟩,?_⟩
  · exact fun x hx y hy xy=>(add_lt_add_iff_left d).2 (G.2.1.1 hx hy xy)
  · intro x hx y hy i ih
    simpa only [relative_fOp_shift_grid p D,add_right_inj] using G.2.1.2 x hx y hy i ih
  · intro x hx y hy
    exact ⟨fun h=>(R _ _).1.2 ((G.2.2 x hx y hy).1 h),
      fun h=>(R _ _).2.2 ((G.2.2 x hx y hy).2 h)⟩

theorem relative_cover_output_lower {ρ d : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) {X : Set O} {g : O→O}
    (G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X g) (B : ∀ x∈X,d≤g x) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) X (fun z=>g z-d) := by
  have R := relative_grid_restart p D W
  let h (x : O) := g x-d
  have E (x : O) (hx : x∈X) : d+h x=g x := Ordinal.add_sub_cancel_of_le (B x hx)
  refine ⟨G.1,⟨?_,?_⟩,?_⟩
  · intro x hx y hy xy
    change h x<h y
    exact (add_lt_add_iff_left d).1 ((E x hx).trans_lt ((G.2.1.1 hx hy xy).trans_eq (E y hy).symm))
  · intro x hx y hy i ih
    have T := G.2.1.2 x hx y hy i ih
    rw [←E x hx,←E y hy,relative_fOp_shift_grid p D,add_right_inj] at T
    exact T
  · intro x hx y hy
    have T := G.2.2 x hx y hy
    rw [←E x hx,←E y hy] at T
    exact ⟨fun h=>(R _ _).1.1 (T.1 h),fun h=>(R _ _).2.1 (T.2 h)⟩

private theorem cofinal_period (d : O) (p : 0<d) :
    ∀ x<d*ω, ∃ n:ℕ, x<d*(n:O) := by
  intro x xx
  have h := (Ordinal.lt_mul_iff_div_lt p.ne').1 xx
  obtain ⟨n,e⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt h)
  exact ⟨n,(Ordinal.lt_mul_iff_div_lt p.ne').2 ((lt_add_one _).trans_eq e)⟩

theorem relative_wall_nat_repeat {ρ d : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) (n : ℕ) : Wall (rel1 ρ) (d*(n:O)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    intro x hx y hy r
    have z := nonpos_iff_eq_zero.1 hx
    rw [z] at r
    exact (strict_rel1_pos p hy r).false
  | succ n ih =>
    let e := d*(n:O)
    have ed : ρ∣e := dvd_mul_of_dvd_left D _
    have R := relative_grid_restart p ed ih
    rw [Nat.cast_succ,mul_add_one]
    intro x hx y hy r
    by_cases h : x≤e
    · exact ih _ h _ (le_self_add.trans_lt hy) r
    · have xE := Ordinal.add_sub_cancel_of_le (lt_of_not_ge h).le
      have yE := Ordinal.add_sub_cancel_of_le (le_self_add.trans_lt hy).le
      have xB : x-e≤d := (add_le_add_iff_left e).1 (xE.trans_le hx)
      have yB : d<y-e := (add_lt_add_iff_left e).1 (hy.trans_eq yE.symm)
      exact W _ xB _ yB ((R _ _).1.1 (by rwa [xE,yE]))

theorem relative_period_limit_no_incoming {ρ d : O} (p : 0<ρ) (dp : 0<d)
    (D : ρ∣d) (W : Wall (rel1 ρ) d) {x y : O}
    (xL : x<d*ω) (Ly : d*ω≤y) : ¬rel1 ρ x y := by
  obtain ⟨n,N⟩ := cofinal_period d dp x xL
  have E : d*(n:O)<d*ω := (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 _)
  exact relative_wall_nat_repeat p D W n x N.le y (E.trans_le Ly)

/-- Exact finite-cover criterion for row one at the limit of any divisible
hard-wall period. A single representative block suffices for every test;
an arbitrary-length sequence of finite checks is not used as a witness. -/
theorem relative_period_limit_pull_iff {ρ d b : O} (p : 0<ρ) (dp : 0<d) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) :
    let L := d*ω
    rel1 ρ L b ↔ L≤b ∧ ∀ Y : Finset O,
      (∀ y∈Y,L≤y ∧ y<b) → IsRhoClosed ρ (↑Y:Set O) →
      ∃ g : O→O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g ∧ ∀ y∈Y,g y≤d := by
  let L := d*ω
  have Ld : ρ∣L := dvd_mul_of_dvd_left D _
  constructor
  · intro r
    refine ⟨rel1_le r,?_⟩
    intro Y hy cy
    by_cases NE : Y.Nonempty
    · have Lb := (hy _ NE.choose_spec).1.trans_lt (hy _ NE.choose_spec).2
      let Z := insert L Y
      have cZ : IsRhoClosed ρ (↑Z:Set O) := by
        apply (lemma_2_2_3_f0 p).2
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|h
        · rw [(fOp_zero_eq_self_iff_dvd p).2 Ld]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((lemma_2_2_3_f0 p).1 cy _ h)
      have zB (z : O) (m : z∈Z) : L≤z ∧ z<b := by
        rcases Finset.mem_insert.mp m with rfl|h
        · exact ⟨le_rfl,Lb⟩
        · exact hy _ h
      obtain ⟨g,C,_,cap,_⟩ := (rel1_spec.1 r).2 ∅ Z (by simp) zB (by simpa using cZ)
      have B0 := cap L (Finset.mem_insert_self _ _)
      obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt dp.ne').1 B0)
      let e := d*(n:O)
      have e0 : e≤g L := by
        change d*(n:O)≤g L
        rw [←N]
        exact Ordinal.mul_div_le _ _
      have e1 : g L<e+d := by
        rw [←mul_add_one]
        exact (Ordinal.lt_mul_iff_div_lt dp.ne').2 (N.trans_lt (lt_add_one _))
      have gB (y : O) (m : y∈Y) : e≤g y ∧ g y≤e+d := by
        have ML : L∈(↑((∅:Finset O)∪Z):Set O) :=
          Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        have MY : y∈(↑((∅:Finset O)∪Z):Set O) :=
          Finset.mem_union_right _ (Finset.mem_insert_of_mem m)
        have gY := C.1.2.1.1.monotoneOn ML MY (hy y m).1
        refine ⟨e0.trans gY,le_of_not_gt (fun YB=>?_ )⟩
        have edge := (C.1.2.2 L ML y MY).1
          (relative_first_between (hy y m).1 (hy y m).2.le r)
        have ww := relative_wall_nat_repeat p D W (n+1)
        rw [Nat.cast_succ,mul_add_one] at ww
        exact ww _ e1.le _ YB edge
      have E : ρ∣e := dvd_mul_of_dvd_left D _
      refine ⟨fun z=>g z-e,
        relative_cover_output_lower p E (relative_wall_nat_repeat p D W n)
          (covering_of_subset_closed cy
            (fun z h=>Finset.mem_union_right _ (Finset.mem_insert_of_mem h)) C.1)
          (fun y hy=>(gB y hy).1),?_⟩
      intro y ym
      exact (add_le_add_iff_left e).1 ((Ordinal.add_sub_cancel_of_le (gB y ym).1).trans_le (gB y ym).2)
    · refine ⟨id,⟨cy,⟨fun _ _ _ _ h=>h,fun _ _ _ _ _ _=>Iff.rfl⟩,fun _ _ _ _=>⟨id,id⟩⟩,?_⟩
      intro y ym
      exact (NE ⟨y,ym⟩).elim
  · rintro ⟨Lb,H⟩
    refine rel1_spec.2 ⟨Lb,?_⟩
    intro X Y xa yb C
    have cx : IsRhoClosed ρ (↑X:Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro x hx
      have q := (lemma_2_2_3_f0 p).1 C x (Finset.mem_union_left _ hx)
      rcases Finset.mem_union.mp q with Xq|Yq
      · exact Xq
      · exact ((xa _ hx).not_ge ((yb _ Yq).1.trans (fOp_zero_le _ _))).elim
    have cy : IsRhoClosed ρ (↑Y:Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro y hy
      have q := (lemma_2_2_3_f0 p).1 C y (Finset.mem_union_right _ hy)
      rcases Finset.mem_union.mp q with Xq|Yq
      · exact ((xa _ Xq).not_ge (by
          have m := (yb _ hy).1
          rw [←Ordinal.add_sub_cancel_of_le m,relative_fOp_shift_grid p Ld]
          exact le_self_add)).elim
      · exact Yq
    obtain ⟨f,F,Fb⟩ := H Y yb cy
    have LX : X.sup id<L := (Finset.sup_lt_iff (mul_pos dp Ordinal.omega0_pos)).2 xa
    obtain ⟨n,N⟩ := cofinal_period d dp _ LX
    let e := d*(n:O)
    have E : ρ∣e := dvd_mul_of_dvd_left D _
    have eL : e<L := (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 _)
    have xE (x : O) (hx : x∈X) : x<e := (Finset.le_sup (f:=id) hx).trans_lt N
    have yE (y : O) (hy : y∈Y) : e<y := eL.trans_le (yb _ hy).1
    let g (z : O) := if z<e then z else e+f z
    have gX (x : O) (hx : x∈X) : g x=x := if_pos (xE x hx)
    have gY (y : O) (hy : y∈Y) : g y=e+f y := if_neg (yE y hy).asymm
    let Wn := relative_wall_nat_repeat p D W n
    have F' := relative_cover_output_shift p E Wn F
    have G : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(X∪Y):Set O) g := by
      refine ⟨C,⟨?_,?_⟩,?_⟩
      · intro x mx y my xy
        rcases Finset.mem_union.mp mx with x0|x1 <;> rcases Finset.mem_union.mp my with y0|y1
        · rwa [gX x x0,gX y y0]
        · rw [gX x x0,gY y y1]
          exact (xE _ x0).trans_le le_self_add
        · exact False.elim ((xE _ y0).not_ge ((yE _ x1).le.trans xy.le))
        · rw [gY x x1,gY y y1]
          exact F'.2.1.1 x1 y1 xy
      · intro x mx y my i ih
        rcases Finset.mem_union.mp mx with x0|x1 <;> rcases Finset.mem_union.mp my with y0|y1
        · rw [gX x x0,gX y y0]
        · rw [gX x x0,gY y y1]
          have L := relative_fOp_below_grid p E ih (xE _ x0)
          exact iff_of_false (L.trans_le (yE _ y1).le).ne (L.trans_le le_self_add).ne
        · rw [gY x x1,gX y y0]
          have K : e≤fOp ρ i x := by
            rw [←Ordinal.add_sub_cancel_of_le (yE _ x1).le,relative_fOp_shift_grid p E]
            exact le_self_add
          have K' : e≤fOp ρ i (e+f x) := by rw [relative_fOp_shift_grid p E]; exact le_self_add
          exact iff_of_false ((xE _ y0).trans_le K).ne.symm ((xE _ y0).trans_le K').ne.symm
        · rw [gY x x1,gY y y1]
          exact F'.2.1.2 x x1 y y1 i ih
      · intro x mx y my
        rcases Finset.mem_union.mp mx with x0|x1 <;> rcases Finset.mem_union.mp my with y0|y1
        · rw [gX x x0,gX y y0]; exact ⟨id,id⟩
        · exact ⟨fun r=>(relative_period_limit_no_incoming p dp D W (xa _ x0) (yb _ y1).1 r).elim,
            fun r=>(relative_period_limit_no_incoming p dp D W (xa _ x0) (yb _ y1).1 (rel2_le_rel1 r)).elim⟩
        · exact ⟨fun r=>((xa _ y0).not_ge ((yb _ x1).1.trans (rel1_le r))).elim,
            fun r=>((xa _ y0).not_ge ((yb _ x1).1.trans (rel2_le r))).elim⟩
        · rw [gY x x1,gY y y1]; exact F'.2.2 x x1 y y1
    refine ⟨g,⟨G,gX⟩,fun x hx y hy=>(xE _ hx).trans_le
      ((gY y hy).symm ▸ le_self_add),?_,fun _ _=>trivial⟩
    intro y hy
    rw [gY y hy]
    have Bn : d*((n+1:ℕ):O)<L :=
      (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 _)
    rw [Nat.cast_succ,mul_add_one] at Bn
    exact ((add_le_add_iff_left e).2 (Fb _ hy)).trans_lt Bn

#print axioms relative_wall_nat_repeat
#print axioms relative_period_limit_pull_iff
end LogicUnity.CrossRepo.DotWilkenHeight
