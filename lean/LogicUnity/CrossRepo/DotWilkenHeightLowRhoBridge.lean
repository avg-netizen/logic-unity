import LogicUnity.CrossRepo.DotWilkenHeightGridIndex
import LogicUnity.CrossRepo.Wilken2021Chi
import LogicUnity.CrossRepo.Wilken2021Upsilon
import LogicUnity.CrossRepo.Wilken2021BaseAdd

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (A admissible_epsilon native_kappa_gt_one on_grid rel1)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1)

private abbrev O := Ordinal.{0}

private theorem logend_eq_of_last_power {ξ η j : O} (E : ξ=(ω:O)^η*(j+1)) :
    logend ξ=η := by
  have p := Ordinal.opow_pos η Ordinal.omega0_pos
  have ξp : ξ≠0 := E ▸ (mul_pos p (zero_le.trans_lt (lt_add_one j))).ne'
  apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.injective
  exact (opow_logend ξp).trans (tEnd_eq (isPrincipal_add_omega0_opow η) p.ne' E)

theorem native_lh2_from_powerCap_at_exponent {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (nt : ξ<muVal rows α) (xp : 0<ξ) (G : logend ξ=η)
    (cap : powerCap rows α η=α*(η+1)) :
    lh2 rows (nuVal rows α ξ)=nuVal rows α ξ+kappaVal rows α*logend ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨γ,j,E⟩ := exact_last_power xp
  have F : γ=η := (logend_eq_of_last_power E).symm.trans G
  subst γ
  have xy : (ω:O)^η≤ξ := by
    rw [E]
    calc (ω:O)^η = (ω:O)^η*1 := (mul_one _).symm
         _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _
  have ηnt := xy.trans_lt nt
  have I : powerWidthIdx rows α η=η+1 := mul_left_cancel₀ p.ne' cap
  have wid : nuWidth rows α ξ=kappaVal rows α*(η+1) := by
    have xx : ξ=(ω:O)^η*j+(ω:O)^η := E.trans (mul_add_one _ _)
    rw [xx,nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) (xx ▸ nt),
      ←powerWidthIdx_mul hR aa ep ηnt,I]
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let m := lh2 rows v
  have dv := (nuVal_mem_nuSet hR a1 aa ai nt.le).2.1
  obtain ⟨vm,_,dm⟩ := nuVal_le_lh2_le_lhVal hR a1 aa ai nt.le
  obtain ⟨i,J⟩ := on_grid kp dv dm vm
  change m=v+k*i at J
  have K := nuWidth_endpoint hR aa ep nt
  rw [wid,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt] at K
  change v+k*(η+1)=m+k at K
  rw [J,add_assoc,←mul_add_one] at K
  have H := mul_left_cancel₀ kp.ne' (add_left_cancel K)
  have T : η=i := by
    rcases lt_trichotomy η i with l|e|l
    · exact False.elim (H.not_lt ((Order.add_one_le_of_lt l).trans_lt (lt_add_one i)))
    · exact e
    · exact False.elim (H.symm.not_lt ((Order.add_one_le_of_lt l).trans_lt (lt_add_one η)))
  rw [G,T]
  exact J


theorem native_lh2_at_low_trailing_exponent {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (nt : ξ<muVal rows α) (low : logend ξ≤α) :
    lh2 rows (nuVal rows α ξ)=nuVal rows α ξ+kappaVal rows α*logend ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  rcases eq_zero_or_pos ξ with rfl|xp
  · have z : logend (0:O)=0 := by simp [logend]
    rw [z,mul_zero,add_zero,lh2_nuVal_zero hR a1 aa ai,nuVal_zero hR a1 aa ai]
  · obtain ⟨η,j,E⟩ := exact_last_power xp
    have G := logend_eq_of_last_power E
    have xy : (ω:O)^η≤ξ := by
      rw [E]
      calc (ω:O)^η = (ω:O)^η*1 := (mul_one _).symm
           _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _
    have ηnt := xy.trans_lt nt
    have cap : powerCap rows α η=α*(η+1) := by
      rw [G] at low
      rcases low.lt_or_eq with lt|eq
      · exact powerCap_below_base hR aa ep lt ηnt
      · rw [eq]
        have H : (ω:O)^α<muVal rows α := (congrArg (fun x : O => ω^x) eq).symm.trans_lt ηnt
        exact powerCap_at_base hR aa ep (ep.symm.trans_lt H)
    have I : powerWidthIdx rows α η=η+1 := mul_left_cancel₀ p.ne' cap
    have wid : nuWidth rows α ξ=kappaVal rows α*(η+1) := by
      have xx : ξ=(ω:O)^η*j+(ω:O)^η := E.trans (mul_add_one _ _)
      rw [xx,nuWidth_shift hR aa ep (Ordinal.opow_pos _ Ordinal.omega0_pos) (xx ▸ nt),
        ←powerWidthIdx_mul hR aa ep ηnt,I]
    let v := nuVal rows α ξ
    let k := kappaVal rows α
    let m := lh2 rows v
    have dv := (nuVal_mem_nuSet hR a1 aa ai nt.le).2.1
    obtain ⟨vm,_,dm⟩ := nuVal_le_lh2_le_lhVal hR a1 aa ai nt.le
    obtain ⟨i,J⟩ := on_grid kp dv dm vm
    change m=v+k*i at J
    have K := nuWidth_endpoint hR aa ep nt
    rw [wid,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai nt] at K
    change v+k*(η+1)=m+k at K
    rw [J,add_assoc,←mul_add_one] at K
    have H := mul_left_cancel₀ kp.ne' (add_left_cancel K)
    have T : η=i := by
      rcases lt_trichotomy η i with l|e|l
      · exact False.elim (H.not_lt ((Order.add_one_le_of_lt l).trans_lt (lt_add_one i)))
      · exact e
      · exact False.elim (H.symm.not_lt ((Order.add_one_le_of_lt l).trans_lt (lt_add_one η)))
    rw [G,T]
    exact J

theorem wilken_rho_at_low_exponent {α ξ : O} (ep : (ω:O)^α=α) (low : logend ξ≤α) :
    rhoOp (baseΩ α) ξ=α*logend ξ := by
  let η := logend ξ
  have ⟨a1,ai⟩ := admissible_epsilon ep
  rcases low.lt_or_eq with lt|eq
  · have B : limPart η<baseΩ α 0 := ((Ordinal.mul_div_le η ω).trans_lt lt)
    rw [rhoOp,chi_of_lt B,Nat.cast_zero,Ordinal.sub_zero,limPart_add_mod,baseΩ_zero]
  · have wa : (ω:O)≤α := (Ordinal.opow_one (ω:O)).symm.trans_le
      (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone a1.le).trans_eq ep)
    have D : (ω:O)∣α :=
      principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
        (principal_of_eps ep) (zero_lt_one.trans a1).ne' wa
    have z : α%ω=0 := Ordinal.mod_eq_zero_of_dvd D
    have L : limPart α=α := by
      have H := limPart_add_mod α
      simpa only [z,add_zero] using H
    unfold rhoOp
    rw [eq,L,z,Ordinal.sub_eq_zero_iff_le.2 zero_le,add_zero,baseΩ_zero]

/-- A native arithmetic bridge for every nonterminal ν-block with
last exponent at most its epsilon base. The returned Wilken index is
an actual relative row-one minimum in the order-reduction chart. -/
theorem native_wilken_rho_agreement {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (nt : ξ<muVal rows α) (low : logend ξ≤α) :
    let c := lowerChart rows α (nuVal rows α ξ) (lh2 rows (nuVal rows α ξ))
    Min1 (rel1 α) c ∧ relativeIndex α c=Ordinal.lift.{1} (rhoOp (baseΩ α) ξ) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have E := native_lh2_at_low_trailing_exponent hR aa ep nt low
  have L : liftChart rows α (nuVal rows α ξ) (α*logend ξ)=lh2 rows (nuVal rows α ξ) := by
    rw [←add_zero (α*logend ξ),lift_mul_add a0,kappaVal_zero hR,add_zero,E]
  rw [←L,chart_inverse hR aa ep,wilken_rho_at_low_exponent ep low]
  exact ⟨low_grid_is_minimum ep low,low_grid_exact_relative_index ep low⟩

#print axioms native_lh2_at_low_trailing_exponent
#print axioms wilken_rho_at_low_exponent
#print axioms native_wilken_rho_agreement
end LogicUnity.CrossRepo.DotWilkenHeight
