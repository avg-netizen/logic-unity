import LogicUnity.CrossRepo.DotWilkenHeightPeriodicCaps

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon answer_add_closed tower)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1 IsLh Wall)
open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two opow_lt_canonicalAnswer_two)

private theorem omega_sq_form : (ω:O)^(2:O)=ω*ω := by
  rw [←one_add_one_eq_two,Ordinal.opow_add_one,Ordinal.opow_one]

private theorem below_omega_sq_form {η : O} (h : η<(ω:O)^(2:O)) :
    ∃ n k : ℕ, η=ω*(n:O)+(k:O) := by
  rw [omega_sq_form] at h
  obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt Ordinal.omega0_pos.ne').1 h)
  obtain ⟨k,K⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt η Ordinal.omega0_pos.ne')
  exact ⟨n,k,(Ordinal.div_add_mod η ω).symm.trans (by rw [N,K])⟩

/-- All terminal powers with exponent below ω² have their entire
physical relative cap inside the next α-cell, not only a root rank bound. -/
theorem terminal_cap_below_omega_sq {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (small : η<(ω:O)^(2:O))
    (H : (ω:O)^η=muVal rows α) : terminalCap rows α η<α*(η+1) := by
  obtain ⟨n,k,rfl⟩ := below_omega_sq_form small
  have a1 := (admissible_epsilon ep).1
  cases k with
  | zero =>
    rw [Nat.cast_zero,add_zero] at H ⊢
    cases n with
    | zero =>
      simp at H
      exact False.elim (Ordinal.one_lt_omega0.not_ge ((omega0_le_muVal hR aa ep).trans_eq H.symm))
    | succ n =>
      let ζ := ω*((n+1:ℕ):O)
      have lim : Order.IsSuccLimit ζ :=
        Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast Nat.zero_lt_succ n)
      have H0 : (ω:O)^(ζ+((0:ℕ):O))=muVal rows α := by
        rw [Nat.cast_zero,add_zero]
        exact H
      obtain ⟨e,R,_,_,U⟩ := terminal_finite_tail_cut_bounds hR aa ep lim 0 H0
      have ⟨_,E,_⟩ := relative_omega_period a1 (relative_omega_finite_periods a1 n)
      rw [←mul_add_one,←Nat.cast_succ] at E
      rw [(periodic_powerCap hR aa ep (n+1)).1 (Nat.zero_lt_succ n) H.le] at R
      have eE : e=α*ζ+1 := (E.2 R.1).antisymm (R.2 E.1)
      simp only [Nat.cast_zero,add_zero,zero_add,mul_one,eE] at U
      rw [add_assoc] at U
      have P : IsPrincipal (·+·) α := ep ▸ Ordinal.isPrincipal_add_omega0_opow α
      rw [P.add_eq_right a1,←mul_add_one] at U
      exact U
  | succ k =>
    simp only [Nat.cast_succ,←add_assoc] at H ⊢
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      (lt_add_one (ω*(n:O)+(k:O)))).trans_eq H
    obtain ⟨d,da,D⟩ := terminal_succ_cap hR aa ep H
    rw [D,(periodic_powerCap hR aa ep n).2 k nt]
    rw [show α*(ω*(n:O)+(k:O)+1+1)=α*(ω*(n:O)+(k:O)+1)+α from mul_add_one _ _]
    exact (add_lt_add_iff_left _).2 da

theorem wall_below_A_on_mu_below_omega_omega_sq {rows : Rows} (hR : presents (·≤2) false rows)
    {s : O} (hs : s<A)
    (small : ∀ α≤s, (ω:O)^α=α → muVal rows α<(ω:O)^((ω:O)^(2:O))) :
    lhVal s<A := by
  let T := (ω:O)^(2:O)
  let M := s*T
  have oneA : (1:O)<A := by simpa using nat_lt_canonicalAnswer_two 1
  have T_A : T<A := opow_lt_canonicalAnswer_two (by simpa using nat_lt_canonicalAnswer_two 2)
  have MA : M<A := RnCoreBoundEpsilonClosure.canonicalAnswer_two_mul_lt hs T_A
  have limT : Order.IsSuccLimit T := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 (zero_lt_one.trans one_lt_two).ne'
  have B (α : O) (as:α≤s) (ep:(ω:O)^α=α) (η : O) (H:(ω:O)^η=muVal rows α) :
      terminalCap rows α η<M := by
    have aa := as.trans_lt hs
    have lt := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (H.trans_lt (small α as ep))
    exact (terminal_cap_below_omega_sq hR aa ep lt H).trans_le
      ((mul_le_mul_left as _).trans (mul_le_mul_right (limT.add_one_lt lt).le _))
  have E := initial_terminal_caps_envelope hR hs B s le_rfl
  have BA := opow_lt_canonicalAnswer_two (answer_add_closed MA oneA)
  exact E.trans (opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two
    (answer_add_closed (answer_add_closed BA hs) oneA)))

theorem crossing_requires_mu_at_least_omega_omega_sq {rows : Rows} (hR : presents (·≤2) false rows)
    {s : O} (hs : s<A) (bad : A≤lhVal s) :
    ∃ α≤s, (ω:O)^α=α ∧ (ω:O)^((ω:O)^(2:O))≤muVal rows α := by
  by_contra h
  push Not at h
  exact bad.not_gt (wall_below_A_on_mu_below_omega_omega_sq hR hs h)

#print axioms terminal_cap_below_omega_sq
#print axioms crossing_requires_mu_at_least_omega_omega_sq
end LogicUnity.CrossRepo.DotWilkenHeight
