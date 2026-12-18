import LogicUnity.CrossRepo.DotWilkenHeightRelativeCycle

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon)
open RnKappaIndex (Min1 IsLh Wall)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence

theorem relative_grid_restart_lh {ρ d x y : O} (p : 0<ρ) (D : ρ∣d)
    (W : Wall (rel1 ρ) d) (R : IsLh (rel1 ρ) x y) :
    IsLh (rel1 ρ) (d+x) (d+y) := by
  have t := relative_grid_restart p D W
  refine ⟨(t x y).1.2 R.1,?_⟩
  intro z h
  have dz := le_self_add.trans (rel1_le h)
  have E := Ordinal.add_sub_cancel_of_le dz
  have h' : rel1 ρ x (z-d) := (t _ _).1.1 (E.symm ▸ h)
  exact E.symm.trans_le ((add_le_add_iff_left _).2 (R.2 h'))

private theorem first_coeff_mul_add_base {α : O} (A : 1+α=α) (n : ℕ) :
    (α+1)*(n:O)+α=α*((n+1:ℕ):O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n.succ:ℕ):O)=(n:O)+1 by exact Nat.cast_succ n,mul_add_one,add_assoc]
    rw [show (α+1)+α=α+α by rw [add_assoc,A],←add_assoc,ih,
      ←mul_add_one,←Nat.cast_succ]

private theorem first_coeff_mul_add_tail {α σ : O} (A : 1+α=α) (S : 1+σ=σ) (n : ℕ) :
    (α+1)*(n:O)+σ=α*(n:O)+σ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ,mul_add_one,add_assoc,show (α+1)+σ=α+σ by rw [add_assoc,S],
      ←add_assoc,first_coeff_mul_add_base A n]
    simp only [Nat.cast_succ,mul_add_one]

private theorem one_add_limit_local {s : O} (L : Order.IsSuccLimit s) : 1+s=s := by
  have ow : ω≤s := by
    by_contra! h
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 h
    subst s
    cases n with
    | zero => exact L.ne_bot (by simp)
    | succ n =>
      rw [Nat.cast_succ] at L
      exact (L.add_one_lt (lt_add_one (n:O))).false
  calc (1:O)+s = 1+(ω+(s-ω)) := by rw [Ordinal.add_sub_cancel_of_le ow]
     _ = s := by rw [←add_assoc,Ordinal.one_add_omega0,Ordinal.add_sub_cancel_of_le ow]

theorem relative_cycle_limit_cell {α η : O} (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (bound : η<α*ω) :
    Min1 (rel1 α) (α*η) ∧
    ((∃ n : ℕ, η=α*((n+1:ℕ):O)) ∧ IsLh (rel1 α) (α*η) (α*(η+1)) ∨
      (∃ r<α, IsLh (rel1 α) (α*η) (α*η+r) ∧
        ¬∃ j, α*η+r=α*(j+1))) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have h1 : 1+α=α := ai.2 1 a1
  have da := (Ordinal.lt_mul_iff_div_lt p.ne').1 bound
  obtain ⟨m,M⟩ := Ordinal.lt_omega0.1 da
  let σ := η%α
  let d := α*(α+1)
  have D : α*(m:O)+σ=η := by rw [←M]; exact Ordinal.div_add_mod _ _
  have r₀ : σ<α := Ordinal.mod_lt _ p.ne'
  rcases eq_zero_or_pos σ with Z|positive
  · rw [Z,add_zero] at D
    rcases m with rfl|n
    · rw [Nat.cast_zero,mul_zero] at D
      exact False.elim (lim.ne_bot D.symm)
    · let e := d*(n:O)
      have ed : α∣e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have W := relative_cycle_wall_mul_nat ep n
      have E : e+α*α=α*η := by
        rw [←D]
        change (α*(α+1))*(n:O)+α*α=α*(α*((n+1:ℕ):O))
        rw [mul_assoc,←mul_add,first_coeff_mul_add_base h1]
      obtain ⟨S,R,_⟩ := relative_first_crossing_cell (ep ▸ isSuccLimit_omega0_opow p)
      rw [ep] at S R
      have Sm := (relative_grid_restart_min1 p ed W (mul_pos p p)).2 S
      have RR := relative_grid_restart_lh p ed W R
      rw [←add_assoc,E,←mul_add_one] at RR
      exact ⟨E ▸ Sm,Or.inl ⟨⟨n,D.symm⟩,RR⟩⟩
  · have Sl : Order.IsSuccLimit σ := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit σ with z|⟨v,z⟩|l
      · exact (positive.ne' z).elim
      · have B : (α*(m:O)+v)+1=η := by rw [add_assoc,←Order.succ_eq_add_one,z,D]
        exact False.elim ((lim.add_one_lt ((lt_add_one _).trans_eq B)).ne B)
      · exact l
    let e := d*(m:O)
    have ed : α∣e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have W := relative_cycle_wall_mul_nat ep m
    have E : e+α*σ=α*η := by
      rw [←D]
      change (α*(α+1))*(m:O)+α*σ=α*(α*(m:O)+σ)
      rw [mul_assoc,←mul_add,first_coeff_mul_add_tail h1 (one_add_limit_local Sl)]
    obtain ⟨r,rα,R,S⟩ := relative_cell_classifier_eps ep r₀ positive
    have Sm := (relative_grid_restart_min1 p ed W (mul_pos p positive)).2 S
    have RR := relative_grid_restart_lh p ed W R
    rw [←add_assoc,E] at RR
    have no : ¬∃ j, α*η+r=α*(j+1) := by
      rintro ⟨j,J⟩
      have lo : η≤j+1 := (mul_le_mul_iff_right₀ p).1 (le_self_add.trans_eq J)
      have hi : j+1<η+1 := (mul_lt_mul_iff_right₀ p).1 (by
        rw [←J,mul_add_one]
        exact (add_lt_add_iff_left _).2 rα)
      have eq := lo.antisymm (Order.le_of_lt_succ hi)
      exact (lim.add_one_lt ((lt_add_one j).trans_eq eq.symm)).ne eq.symm
    exact ⟨E ▸ Sm,Or.inr ⟨r,rα,E ▸ RR,no⟩⟩


private theorem cut_from_exact_prior {R : Rows} {α η : O} (p : 0<α)
    (l : Order.IsSuccLimit η)
    (S : ∀ γ < η, powerCap R α γ=α*(γ+1)) :
    limitPowerCut R α η=α*η := by
  let f := fun γ : Set.Iio η => powerWidthIdx R α γ.val
  have E (γ : Set.Iio η) : f γ=γ.val+1 := (mul_left_cancel₀ p.ne') (S γ γ.2)
  unfold limitPowerCut
  congr 1
  change (⨆ γ,f γ)=η
  refine le_antisymm (Ordinal.iSup_le fun γ=>(E γ).trans_le (l.add_one_lt γ.2).le) ?_
  apply le_of_forall_lt
  intro x h
  exact ((lt_add_one x).trans_eq (E ⟨x,h⟩).symm).trans_le (Ordinal.le_iSup f ⟨x,h⟩)

private theorem plus_tail_base {α η r : O} (ep : (ω:O)^α=α) (rt : r<α) :
    α*η+r+α=α*(η+1) := by
  rw [add_assoc,mul_add_one,((admissible_epsilon ep).2).2 r rt]

/-- The whole first repeating corridor, not a finite suffix of the first
critical quotient: all exponents below α·ω have exact native width. -/
theorem powerCap_first_cycles {R : Rows} (hR : presents (·≤2) false R) {α η : O}
    (aa : α<A) (ep : (ω:O)^α=α) (B : η<α*ω) (nt : (ω:O)^η<muVal R α) :
    powerCap R α η=α*(η+1) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  induction η using Ordinal.limitRecOn with
  | zero => exact powerCap_below_base hR aa ep p nt
  | add_one η ih =>
    have h := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one η)).trans nt
    rw [powerCap_succ hR aa ep nt,ih ((lt_add_one η).trans B) h,←mul_add_one]
  | limit η l ih =>
    have Cut := cut_from_exact_prior p l
      (fun γ H=>ih γ H (H.trans B)
        (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono H).trans nt))
    obtain ⟨M,S⟩ := relative_cycle_limit_cell ep l B
    have root : relRoot α (α*η)=α*η := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun h=>M _ h (relRoot_reaches _ _))
    obtain ⟨e,_,R,_,Y,N⟩ := native_power_limit_cap hR aa ep l nt
    rw [Cut,root] at R
    rcases S with on|off
    · have R' := on.2
      have E : e=α*(η+1) := (R'.2 R.1).antisymm (R.2 R'.1)
      exact (Y ⟨η,E⟩).trans E
    · obtain ⟨r,ra,R',no⟩ := off
      have E : e=α*η+r := (R'.2 R.1).antisymm (R.2 R'.1)
      exact (N (E ▸ no)).trans ((congrArg (fun x : O=>x+α) E).trans (plus_tail_base ep ra))

theorem terminalCap_first_cycles {R : Rows} (hR : presents (·≤2) false R) {α η : O}
    (aa : α<A) (ep : (ω:O)^α=α) (B : η<α*ω) (term : (ω:O)^η=muVal R α) :
    terminalCap R α η<α*(η+2) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  induction η using Ordinal.limitRecOn with
  | zero =>
    exact False.elim (one_lt_omega0.not_ge ((omega0_le_muVal hR aa ep).trans_eq
      (term.symm.trans (Ordinal.opow_zero _))))
  | add_one η _ =>
    have h := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (lt_add_one η)).trans_eq term
    obtain ⟨r,ra,E⟩ := terminal_succ_cap hR aa ep term
    rw [E,powerCap_first_cycles hR aa ep ((lt_add_one η).trans B) h]
    have H : α*(η+1)+r<α*((η+1)+1) := by
      exact ((add_lt_add_iff_left (α*(η+1))).2 ra).trans_eq (mul_add_one _ _).symm
    exact H.trans_le ((mul_le_mul_iff_right₀ p).2 ((add_le_add_iff_left _).2 one_le_two))
  | limit η l _ =>
    have Cut := cut_from_exact_prior (R:=R) p l
      (fun γ H=>powerCap_first_cycles hR aa ep (H.trans B)
        (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono H).trans_eq term))
    obtain ⟨e,Reach,_,_,U⟩ := terminal_finite_tail_cut_bounds hR aa ep l 0 (by simpa using term)
    rw [Cut] at Reach
    obtain ⟨_,on|off⟩ := relative_cycle_limit_cell ep l B
    · have T := on.2
      have E := (T.2 Reach.1).antisymm (Reach.2 T.1)
      simpa only [Nat.cast_zero,add_zero,zero_add,mul_one,E,←mul_add_one,add_assoc,one_add_one_eq_two] using U
    · obtain ⟨r,ra,T,_⟩ := off
      have E := (T.2 Reach.1).antisymm (Reach.2 T.1)
      have u : terminalCap R α η<α*(η+1) := by
        simpa only [Nat.cast_zero,add_zero,zero_add,mul_one,E,plus_tail_base ep ra] using U
      exact u.trans_le ((mul_le_mul_iff_right₀ p).2 ((add_le_add_iff_left _).2 one_le_two))

#print axioms relative_cycle_limit_cell
#print axioms powerCap_first_cycles
#print axioms terminalCap_first_cycles
end LogicUnity.CrossRepo.DotWilkenHeight
