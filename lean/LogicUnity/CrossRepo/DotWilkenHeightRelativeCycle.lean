import LogicUnity.CrossRepo.DotWilkenHeightRelativeRestart

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel2_le_rel1 admissible_epsilon)
open RnKappaIndex (Wall Min1)
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)

theorem first_relative_cycle_wall {α : O} (ep : (ω:O)^α=α) :
    Wall (rel1 α) (α*(α+1)) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  obtain ⟨_,_,W⟩ := relative_first_crossing_cell (ep ▸ isSuccLimit_omega0_opow ap)
  rw [ep] at W
  simpa only [mul_add_one] using W

theorem no_relative_rowTwo_first_cycle {α x y : O}
    (ep : (ω:O)^α=α) (xy : x<y) (bound : y≤α*(α+1)) : ¬rel2 α x y := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  intro r
  have d : α∣y := by
    by_contra n
    let j := y/α
    have yz : α*j+y%α=y := Ordinal.div_add_mod y α
    have rem : 0<y%α := by
      apply pos_iff_ne_zero.2
      intro h
      rw [h,add_zero] at yz
      exact n ⟨j,yz.symm⟩
    exact no_rel2_in_cell ap xy
      ((lt_add_of_pos_right _ rem).trans_eq yz)
      (yz.symm.trans_lt ((add_lt_add_iff_left _).2 (Ordinal.mod_lt _ ap.ne'))) r
  obtain ⟨j,rfl⟩ := d
  have jl := (mul_le_mul_iff_right₀ ap).1 bound
  rcases jl.lt_or_eq with l|e
  · exact (low_grid_is_minimum ep (Order.le_of_lt_succ l)) _ xy (rel2_le_rel1 r)
  · rw [e] at xy r
    exact no_proper_rel2_into_succ_multiple ap xy r

theorem relative_cycle_wall_mul_nat {α : O} (ep : (ω:O)^α=α) (n : ℕ) :
    Wall (rel1 α) ((α*(α+1))*(n:O)) := by
  let d := α*(α+1)
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    intro x hx y hy r
    have z := nonpos_iff_eq_zero.1 hx
    rw [z] at r
    exact (strict_rel1_pos ap hy r).false
  | succ n ih =>
    let e := d*(n:O)
    have ed : α∣e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have R := relative_grid_restart ap ed ih
    rw [Nat.cast_succ,mul_add_one]
    intro x hx y hy r
    by_cases h : x≤e
    · exact ih _ h _ (le_self_add.trans_lt hy) r
    · have xE := Ordinal.add_sub_cancel_of_le (lt_of_not_ge h).le
      have yE := Ordinal.add_sub_cancel_of_le (le_self_add.trans_lt hy).le
      have xB : x-e≤d := (add_le_add_iff_left e).1 (xE.trans_le hx)
      have yB : d<y-e := (add_lt_add_iff_left e).1 (hy.trans_eq yE.symm)
      exact first_relative_cycle_wall ep _ xB _ yB ((R _ _).1.1 (by rwa [xE,yE]))

theorem no_relative_rowTwo_finite_cycles {α x y : O} (ep : (ω:O)^α=α)
    (n : ℕ) (xy : x<y) (bound : y≤(α*(α+1))*(n:O)) : ¬rel2 α x y := by
  let d := α*(α+1)
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero] at bound; exact fun _=>xy.not_ge (bound.trans zero_le)
  | succ n ih =>
    let e := d*(n:O)
    rw [Nat.cast_succ,mul_add_one] at bound
    intro r
    by_cases s : y≤e
    · exact ih s r
    · have ey := lt_of_not_ge s
      have W := relative_cycle_wall_mul_nat ep n
      by_cases t : x≤e
      · exact W x t y ey (rel2_le_rel1 r)
      · have X := Ordinal.add_sub_cancel_of_le (lt_of_not_ge t).le
        have Y := Ordinal.add_sub_cancel_of_le ey.le
        have ed : α∣e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have R := relative_grid_restart ap ed W
        exact no_relative_rowTwo_first_cycle ep
          ((add_lt_add_iff_left e).1 (X.trans_lt (xy.trans_eq Y.symm)))
          ((add_le_add_iff_left e).1 (Y.trans_le bound))
          ((R _ _).2.1 (by rwa [X,Y]))

private theorem cofinal_nat_mul_omega (d : O) (p : 0<d) :
    ∀ x<d*ω, ∃ n:ℕ, x<d*(n:O) := by
  intro x xx
  have h := (Ordinal.lt_mul_iff_div_lt p.ne').1 xx
  obtain ⟨n,e⟩ := Ordinal.lt_omega0.1 (Ordinal.isSuccLimit_omega0.add_one_lt h)
  exact ⟨n,(Ordinal.lt_mul_iff_div_lt p.ne').2 ((lt_add_one _).trans_eq e)⟩

theorem no_relative_rowTwo_cycle_limit {α x y : O} (ep : (ω:O)^α=α)
    (xy : x<y) (bound : y≤(α*(α+1))*ω) : ¬rel2 α x y := by
  let d := α*(α+1)
  have dp := mul_pos (zero_lt_one.trans (admissible_epsilon ep).1)
    (zero_le.trans_lt (lt_add_one α))
  intro r
  rcases bound.lt_or_eq with lt|eq
  · obtain ⟨n,N⟩ := cofinal_nat_mul_omega d dp y lt
    exact no_relative_rowTwo_finite_cycles ep n xy N.le r
  · obtain ⟨n,N⟩ := cofinal_nat_mul_omega d dp x (xy.trans_eq eq)
    have E : d*(n:O)<y := eq.symm ▸ (mul_lt_mul_iff_right₀ dp).2 (Ordinal.natCast_lt_omega0 n)
    exact relative_cycle_wall_mul_nat ep n _ N.le _ E (rel2_le_rel1 r)

#print axioms first_relative_cycle_wall
#print axioms relative_cycle_wall_mul_nat
#print axioms no_relative_rowTwo_cycle_limit
end LogicUnity.CrossRepo.DotWilkenHeight
