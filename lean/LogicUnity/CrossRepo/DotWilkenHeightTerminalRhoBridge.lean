import LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (A admissible_epsilon native_kappa_gt_one on_grid rel1 rel1_le)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1)
private abbrev O := Ordinal.{0}

theorem terminal_cap_contains_preceding_grid {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (ha : η<α)
    (term : (ω:O)^η=muVal rows α) : α*η≤terminalCap rows α η := by
  induction η using Ordinal.limitRecOn with
  | zero => rw [mul_zero]; exact zero_le
  | add_one n _ =>
    obtain ⟨d,_,D⟩ := terminal_succ_cap hR aa ep term
    have old := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one n)).trans_eq term
    rw [D,powerCap_below_base hR aa ep ((lt_add_one n).trans ha) old]
    exact le_self_add
  | limit n lim _ =>
    have cut := limit_cut_through_base hR aa ep lim ha.le term.le
    obtain ⟨e,R,_,L,_⟩ := terminal_finite_tail_cut_bounds hR aa ep lim 0 (by
      rw [Nat.cast_zero,add_zero]; exact term)
    rw [cut] at R
    simpa only [Nat.cast_zero,add_zero] using (rel1_le R.1).trans L

theorem native_lh2_terminal_low {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (ha : η<α)
    (term : (ω:O)^η=muVal rows α) :
    lh2 rows (nuVal rows α ((ω:O)^η))=
      nuVal rows α ((ω:O)^η)+kappaVal rows α*η := by
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let t := terminalCap rows α η
  let m := lh2 rows v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vS := nuVal_mem_nuSet hR a1 aa ai term.le
  have vL := vS.1.2
  have ⟨vm,ml,dm⟩ := nuVal_le_lh2_le_lhVal hR a1 aa ai term.le
  obtain ⟨i,E⟩ := on_grid kp vS.2.1 dm vm
  change m=v+k*i at E
  have lift_eq (j : O) : liftChart rows α v (α*j)=v+k*j := by
    rw [←add_zero (α*j),lift_mul_add p,kappaVal_zero hR,add_zero]
  have le := terminal_cap_contains_preceding_grid hR aa ep ha term
  have HI := terminal_cap_below_base hR aa ep ha term
  have il : i≤η := by
    by_contra! h
    have U : α*(η+1)≤α*i := (mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt h)
    have H := (chart_strictMono (v:=v) hR aa ep).monotone U
    rw [lift_eq i,←E] at H
    exact HI.not_ge ((chart_adjunction hR aa ep vL).1 (H.trans ml))
  have z : v+k*η∈blockJBar rows α q := by
    unfold blockJBar
    rw [if_neg (not_lt_of_ge term.ge)]
    refine ⟨le_self_add,?_⟩
    have L := (chart_adjunction hR aa ep vL).2 le
    rwa [lift_eq η] at L
  have r := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai term.le).2
    ⟨z,dvd_add vS.2.1 (dvd_mul_right _ _)⟩
  have h2 := (isLhK_two_lh2_of_mem_compI hR aa vS.1).2 _ r
  change v+k*η≤m at h2
  rw [E] at h2
  have ei : i=η := il.antisymm ((mul_le_mul_iff_right₀ kp).1 ((add_le_add_iff_left v).1 h2))
  exact E.trans (congrArg (fun x => v+k*x) ei)

/-- Native arithmetic index agreement for the entire low trailing-exponent
corridor, including the actual terminal block when its exponent is low. -/
theorem native_wilken_rho_agreement_closed {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (dom : ξ≤muVal rows α) (low : logend ξ≤α) :
    let c := lowerChart rows α (nuVal rows α ξ) (lh2 rows (nuVal rows α ξ))
    Min1 (rel1 α) c ∧ relativeIndex α c=Ordinal.lift.{1} (rhoOp (baseΩ α) ξ) := by
  rcases dom.lt_or_eq with nt|rfl
  · exact native_wilken_rho_agreement hR aa ep nt low
  · obtain ⟨η,ηp,E⟩ := muVal_exists_opow hR aa ep
    have L : logend (muVal rows α)=η := by
      rw [E]
      have N := (Ordinal.opow_pos η Ordinal.omega0_pos).ne'
      apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective
      change (ω:O)^logend ((ω:O)^η)=(ω:O)^η
      rw [opow_logend N]
      exact tEnd_of_principal (isPrincipal_add_omega0_opow η) N
    have H : η<α := by
      rw [L] at low
      refine low.lt_of_ne fun e => epsilon_mu_ne_base hR aa ep (E.trans ?_)
      rw [e,ep]
    have End := native_lh2_terminal_low hR aa ep H E.symm
    have p := zero_lt_one.trans (admissible_epsilon ep).1
    have Li : liftChart rows α (nuVal rows α (muVal rows α)) (α*η)=
        lh2 rows (nuVal rows α (muVal rows α)) := by
      rw [←add_zero (α*η),lift_mul_add p,kappaVal_zero hR,add_zero]
      rw [E]; exact End.symm
    dsimp only
    rw [←Li,chart_inverse hR aa ep,wilken_rho_at_low_exponent ep low,L]
    exact ⟨low_grid_is_minimum ep H.le,low_grid_exact_relative_index ep H.le⟩

#print axioms native_lh2_terminal_low
#print axioms native_wilken_rho_agreement_closed
end LogicUnity.CrossRepo.DotWilkenHeight
