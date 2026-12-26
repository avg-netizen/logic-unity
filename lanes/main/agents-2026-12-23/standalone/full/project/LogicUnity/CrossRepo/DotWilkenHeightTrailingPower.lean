-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightTrailingPower; 89 of 104 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallRelative

/-! # DotWilkenHeightTrailingPower

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`exact_last_power`, `exact_last_power_dvd_iff`, `earlier_divisible_cofinal_of_last_power`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O)

private theorem pow_dvd_pow_of_le {r v : O} (rv:r≤v) : (ω:O)^r∣(ω:O)^v := by
  refine ⟨(ω:O)^(v-r),?_⟩
  rw [←Ordinal.opow_add, Ordinal.add_sub_cancel_of_le rv]

theorem exact_last_power {q : O} (qp:0<q) :
    ∃ r j : O, q=(ω:O)^r*(j+1) := by
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    let v := Ordinal.log ω q
    let b := (ω:O)^v
    let d := q/b
    let u := q%b
    have bp : 0<b := Ordinal.opow_pos _ Ordinal.omega0_pos
    have bl : b≤q := Ordinal.opow_log_le_self ω qp.ne'
    have E : b*d+u=q := Ordinal.div_add_mod q b
    have ub : u<b := Ordinal.mod_lt q bp.ne'
    rcases eq_zero_or_pos u with uz|up
    · rw [uz,add_zero] at E
      have dl : d<ω := by
        have h := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 q
        rw [Order.succ_eq_add_one,Ordinal.opow_add_one] at h
        change q<b*ω at h
        rw [←E] at h
        exact (mul_lt_mul_iff_right₀ bp).1 h
      obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 dl
      cases n with
      | zero =>
        rw [N,Nat.cast_zero,mul_zero] at E
        exact False.elim (qp.ne' E.symm)
      | succ n =>
        refine ⟨v,n,?_⟩
        rw [N,Nat.cast_succ] at E
        exact E.symm
    · obtain ⟨r,j,R⟩ := ih u (ub.trans_le bl) up
      have re : (ω:O)^r≤(ω:O)^r*(j+1) := by
        rw [←mul_one ((ω:O)^r)] at ⊢
        simp only [mul_one]
        calc (ω:O)^r = (ω:O)^r*1 := (mul_one _).symm
             _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _
      have br : (ω:O)^r< b := (re.trans_eq R.symm).trans_lt ub
      have rv := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 br
      obtain ⟨k,K⟩ := pow_dvd_pow_of_le rv.le
      change b=(ω:O)^r*k at K
      refine ⟨r,k*d+j,?_⟩
      rw [←E,K,R,mul_assoc,←mul_add,add_assoc]

theorem exact_last_power_dvd_iff {q r j s : O} (E:q=(ω:O)^r*(j+1)) :
    (ω:O)^s∣q ↔ s≤r := by
  constructor
  · rintro ⟨d,D⟩
    by_contra! rs
    let z := s-r
    have z0 : 0<z := pos_iff_ne_zero.2 fun h => by
      have C := Ordinal.add_sub_cancel_of_le rs.le
      change r+z=s at C
      rw [h,add_zero] at C
      exact rs.ne C
    have eq := Ordinal.add_sub_cancel_of_le rs.le
    rw [←eq,Ordinal.opow_add,mul_assoc,E] at D
    have F := mul_left_cancel₀ (Ordinal.opow_pos r Ordinal.omega0_pos).ne' D
    have d0 : 0<d := pos_iff_ne_zero.2 fun h=>by
      rw [h,mul_zero] at F
      exact (zero_le.trans_lt (lt_add_one j)).ne' F
    have lim := Ordinal.isSuccLimit_mul_left
      (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 z0.ne') d0
    exact (lim.add_one_lt ((lt_add_one j).trans_eq F)).ne F
  · intro sr
    rw [E]
    exact (pow_dvd_pow_of_le sr).trans (dvd_mul_right _ _)

theorem earlier_divisible_cofinal_of_last_power {q r j s : O}
    (E:q=(ω:O)^r*(j+1)) (sr:s<r) :
    ∀ k<q, ∃ t<q, (ω:O)^s∣t ∧ k<t := by
  let z := r-s
  let d := (ω:O)^z*(j+1)
  let b := (ω:O)^s
  have bp : 0<b := Ordinal.opow_pos _ Ordinal.omega0_pos
  have z0 : 0<z := pos_iff_ne_zero.2 fun h => by
    have C := Ordinal.add_sub_cancel_of_le sr.le
    change s+z=r at C
    rw [h,add_zero] at C
    exact sr.ne C
  have F : q=b*d := by
    change q=(ω:O)^s*((ω:O)^z*(j+1))
    rw [←mul_assoc,←Ordinal.opow_add,show s+z=r from Ordinal.add_sub_cancel_of_le sr.le,E]
  have lim : Order.IsSuccLimit d := Ordinal.isSuccLimit_mul_left
    (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 z0.ne') (zero_le.trans_lt (lt_add_one _))
  intro k kl
  have kd := (Ordinal.lt_mul_iff_div_lt bp.ne').1 (kl.trans_eq F)
  let a := k/b+1
  exact ⟨b*a,((mul_lt_mul_iff_right₀ bp).2 (lim.add_one_lt kd)).trans_eq F.symm,
    dvd_mul_right _ _,(Ordinal.lt_mul_iff_div_lt bp.ne').2 (lt_add_one _)⟩

end LogicUnity.CrossRepo.DotWilkenHeight
