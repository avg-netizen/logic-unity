import LogicUnity.CrossRepo.DotWilkenHeightCycleLimitExact
namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Sum Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon)
open RnKappaIndex (Min1 IsLh Wall)
open RnCarlsonRow2Recurrence RnKappaRecursion

theorem relative_index_after_grid_restart {ρ r e δ : O}
    (ρp : 0<ρ) (D : ρ∣e) (W : Wall (rel1 ρ) e) (δp : 0<δ) (re : r≤e)
    (rm : Min1 (rel1 ρ) r) (absence : ∀ x, r<x → x≤e → ¬Min1 (rel1 ρ) x) :
    relativeIndex ρ (e+δ)=relativeIndex ρ r+relativeIndex ρ δ := by
  classical
  let RR := MinBelow ρ r
  let DD := MinBelow ρ δ
  let ZZ := MinBelow ρ (e+δ)
  let f : RR ⊕ DD → ZZ := fun z=>
    match z with
    | .inl x => ⟨x.1,x.2.1.trans_le (re.trans le_self_add),x.2.2⟩
    | .inr y => if h:y.1=0 then
        ⟨r,re.trans_lt (lt_add_of_pos_right e δp),rm⟩ else
        ⟨e+y.1,(add_lt_add_iff_left _).2 y.2.1,
          (relative_grid_restart_min1 ρp D W (pos_iff_ne_zero.2 h)).2 y.2.2⟩
  have fL (x : RR) : (f (.inl x)).1=x.1 := rfl
  have fR (x : DD) : (f (.inr x)).1=if x.1=0 then r else e+x.1 := by
    by_cases h:x.1=0 <;> simp [f,h]
  have mR (x y : DD) (h : x.1<y.1) : (f (.inr x)).1<(f (.inr y)).1 := by
    rw [fR,fR,if_neg (zero_le.trans_lt h).ne']
    by_cases z:x.1=0
    · rw [if_pos z]
      exact re.trans_lt (lt_add_of_pos_right _ (zero_le.trans_lt h))
    · rw [if_neg z]
      exact (add_lt_add_iff_left _).2 h
  have mLR (x : RR) (y : DD) : (f (.inl x)).1<(f (.inr y)).1 := by
    rw [fL,fR]
    split_ifs
    · exact x.2.1
    · exact x.2.1.trans_le (re.trans le_self_add)
  have mf (x y : RR ⊕ DD) : f x<f y ↔ Sum.Lex (· < ·) (· < ·) x y := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact ⟨fun h=>Sum.Lex.inl h,fun h=>by cases h; exact ‹x<y›⟩
      | inr y =>
        exact iff_of_true (mLR _ _) (Sum.Lex.sep _ _)
    | inr x =>
      cases y with
      | inl y =>
        exact iff_of_false (mLR y x).not_gt (by intro h; cases h)
      | inr y =>
        constructor
        · intro h
          apply Sum.Lex.inr
          rcases lt_trichotomy x y with xy|eq|yx
          · exact xy
          · subst y
            exact False.elim h.false
          · exact False.elim ((mR _ _ yx).not_gt h)
        · intro h
          cases h with
          | inr h => exact mR _ _ h
  have fs : Function.Surjective f := by
    intro z
    rcases lt_trichotomy z.1 r with zr|ze|rz
    · exact ⟨.inl ⟨z.1,zr,z.2.2⟩,Subtype.ext rfl⟩
    · exact ⟨.inr ⟨0,δp,relativeMin_zero ρ⟩,Subtype.ext ((fR _).trans ((if_pos rfl).trans ze.symm))⟩
    · have ez : e<z.1 := lt_of_not_ge fun he=>absence _ rz he z.2.2
      have eq := Ordinal.add_sub_cancel_of_le ez.le
      have lt : z.1-e<δ := (add_lt_add_iff_left _).1 (eq.trans_lt z.2.1)
      have p : z.1-e≠0 := fun h=>by rw [h,add_zero] at eq; exact ez.ne eq
      have M : Min1 (rel1 ρ) (z.1-e) := (relative_grid_restart_min1 ρp D W
        (pos_iff_ne_zero.2 p)).1 (eq.symm ▸ z.2.2)
      exact ⟨.inr ⟨z.1-e,lt,M⟩,Subtype.ext ((fR _).trans ((if_neg p).trans eq))⟩
  have fi : Function.Injective f := by
    intro x y h
    have hv := congrArg (fun z : ZZ => z.val) h
    cases x <;> cases y
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact False.elim ((mLR _ _).ne hv)
    · exact False.elim ((mLR _ _).ne hv.symm)
    · congr 1
      apply le_antisymm
      · exact not_lt.mp fun yy=>(mR _ _ yy).ne hv.symm
      · exact not_lt.mp fun xx=>(mR _ _ xx).ne hv
  let E : Sum.Lex (· < · : RR→RR→Prop) (· < · : DD→DD→Prop) ≃r (· < · : ZZ→ZZ→Prop) :=
    { toEquiv := Equiv.ofBijective _ ⟨fi,fs⟩
      map_rel_iff' := fun {a b}=>mf a b }
  have h := E.ordinalType_congr
  rw [Ordinal.type_sum_lex] at h
  exact h.symm


theorem relative_critical_cycle_data {α : O} (ep : (ω:O)^α=α) (n : ℕ) :
    let d := α*(α+1)
    let c := α*α
    let r := d*(n:O)+c
    Min1 (rel1 α) r ∧ IsLh (rel1 α) r (d*((n+1:ℕ):O)) ∧
      relativeIndex α r=Ordinal.lift.{1} (c*((n+1:ℕ):O)) := by
  let d := α*(α+1)
  let c := α*α
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have cp := mul_pos p p
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow p
  obtain ⟨M,R,_⟩ := relative_first_crossing_cell lim
  rw [ep] at M R
  have E : α*α+α=d := (mul_add_one _ _).symm
  rw [E] at R
  have I := low_grid_exact_relative_index ep (le_rfl : α≤α)
  refine ⟨?_,?_,?_⟩
  · have ED : α∣d*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (relative_grid_restart_min1 p ED (relative_cycle_wall_mul_nat ep n) cp).2 M
  · have ED : α∣d*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have T := relative_grid_restart_lh p ED (relative_cycle_wall_mul_nat ep n) R
    have EN : d*((n+1:ℕ):O)=d*(n:O)+d := by rw [Nat.cast_succ,mul_add_one]
    exact EN.symm ▸ T
  · induction n with
    | zero => simpa only [Nat.cast_zero,mul_zero,zero_add,Nat.zero_add,Nat.cast_one,mul_one] using I
    | succ n ih =>
      let e := d*((n+1:ℕ):O)
      let r := d*(n:O)+c
      have ED : α∣e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have ED' : α∣d*(n:O) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have S := (relative_grid_restart_min1 p ED' (relative_cycle_wall_mul_nat ep n) cp).2 M
      have H : IsLh (rel1 α) r e := by
        change IsLh (rel1 α) (d*(n:O)+c) (d*((n+1:ℕ):O))
        rw [Nat.cast_succ,mul_add_one]
        exact relative_grid_restart_lh p ED' (relative_cycle_wall_mul_nat ep n) R
      have L := relative_index_after_grid_restart p ED (relative_cycle_wall_mul_nat ep (n+1)) cp
        (rel1_le H.1) S (fun _ h h' =>no_old_root_in_component H h h')
      change relativeIndex α (e+c)=Ordinal.lift.{1} (c*((n+1+1:ℕ):O))
      rw [L,ih,I,←Ordinal.lift_add,←mul_add_one]
      simp only [Nat.cast_succ,c]

theorem relative_first_cycle_limit_ordinal {α : O} (ep : (ω:O)^α=α) :
    (α*(α+1))*ω=α*(α*ω) := by
  have a1 := (admissible_epsilon ep).1
  have H : α+1≤α*2 := by
    rw [←one_add_one_eq_two,mul_add,mul_one]
    exact (add_le_add_iff_left _).2 a1.le
  rw [mul_assoc]
  congr 1
  apply le_antisymm _ (mul_le_mul_left le_self_add _)
  exact (mul_le_mul_left H _).trans_eq (by
    rw [mul_assoc,show (2:O)*ω=ω from Ordinal.natCast_mul_omega0 (n:=2) (by decide)])

theorem relative_index_first_cycle_limit {α : O} (ep : (ω:O)^α=α) :
    relativeIndex α (α*(α*ω))=Ordinal.lift.{1} (α*(α*ω)) := by
  let d := α*(α+1)
  let c := α*α
  let L := d*ω
  have V : L=c*ω := (relative_first_cycle_limit_ordinal ep).trans (mul_assoc _ _ _).symm
  let f (n : ULift ℕ) := d*(n.down:O)+c
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have dp : 0<d := mul_pos p (zero_le.trans_lt (lt_add_one _))
  have cD : c≤d := mul_le_mul_right (lt_add_one α).le α
  have up (n : ULift ℕ) : f n<L := by
    calc f n≤ d*(n.down:O)+d := (add_le_add_iff_left _).2 cD
         _ = d*((n.down+1:ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
         _ < L := (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 _)
  have cof (x : O) (h : x<L) : ∃ n : ULift ℕ,x<f n := by
    obtain ⟨n,E⟩ := Ordinal.lt_omega0.1
      (Ordinal.isSuccLimit_omega0.add_one_lt ((Ordinal.lt_mul_iff_div_lt dp.ne').1 h))
    have nx : x<d*(n:O) := (Ordinal.lt_mul_iff_div_lt dp.ne').2 ((lt_add_one _).trans_eq E)
    exact ⟨⟨n⟩,nx.trans_le le_self_add⟩
  have C := relativeIndex_cofinal (ρ:=α) f (fun n=>(up n).le) cof
  rw [←relative_first_cycle_limit_ordinal ep]
  change relativeIndex α L=Ordinal.lift.{1} L
  rw [C,V]
  have cp := mul_pos p p
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    rw [(relative_critical_cycle_data ep n.down).2.2]
    exact (Ordinal.lift_le.2 ((mul_lt_mul_iff_right₀ cp).2 (Ordinal.natCast_lt_omega0 _)).le)
  · have lp : 0<Ordinal.lift.{1} c := by
      have h : Ordinal.lift.{1} (0:O)<Ordinal.lift.{1} c := Ordinal.lift_lt.2 cp
      simpa only [Ordinal.lift_zero] using h
    rw [Ordinal.lift_mul,Ordinal.lift_omega0]
    apply le_of_forall_lt
    intro x h
    have J := (Ordinal.lt_mul_iff_div_lt lp.ne').1 h
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt J)
    have E : x<Ordinal.lift.{1} (c*(n:O)) := by
      rw [Ordinal.lift_mul,Ordinal.lift_natCast]
      exact (Ordinal.lt_mul_iff_div_lt lp.ne').2 ((lt_add_one _).trans_eq N)
    have u := (Ordinal.lift_le.2 ((mul_lt_mul_iff_right₀ cp).2
      (show (n:O)<((n+1:ℕ):O) by exact_mod_cast Nat.lt_succ_self n)).le)
    exact (E.trans_le (u.trans ((relative_critical_cycle_data ep n).2.2).symm.le)).trans_le
      (Ordinal.le_iSup (fun n : ULift ℕ=>relativeIndex α (f n)) ⟨n⟩)

#print axioms relative_index_after_grid_restart
#print axioms relative_critical_cycle_data
#print axioms relative_index_first_cycle_limit
end LogicUnity.CrossRepo.DotWilkenHeight
