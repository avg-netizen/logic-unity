import LogicUnity.CrossRepo.OriginalOmegaPowerBoundary

/-! The omega-power is forced by a finite outgoing edge, despite
being the supremum of infinitely many finite powers. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem epsilon_mul_omega_as_power {a : O} (ea : (ω : O)^a=a) :
    a*ω= (ω : O)^(a+1) := by rw [opow_add_one,ea]

theorem epsilon_omega_power_as_power {a : O} (ea : (ω : O)^a=a) :
    a^ω=(ω : O)^(a*ω) := by rw [opow_mul,ea]

theorem epsilon_omega_power_lt_next_epsilon {a e : O}
    (ea : (ω : O)^a=a) (eE : (ω : O)^e=e) (ae : a<e) :
    a^ω<e := by
  have step : a+1<e := by
    rw [←Order.succ_eq_add_one]
    exact (epsilon_is_limit eE).isSuccPrelimit.succ_lt ae
  have exp : a*ω<e := by
    rw [epsilon_mul_omega_as_power ea]
    exact ((isNormal_opow one_lt_omega0).strictMono step).trans_eq eE
  rw [epsilon_omega_power_as_power ea]
  exact ((isNormal_opow one_lt_omega0).strictMono exp).trans_eq eE

theorem epsilon_lt_omega_power {a : O} (ea : (ω : O)^a=a) : a<a^ω := by
  simpa only [opow_one] using
    (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).strictMono one_lt_omega0

theorem omega_power_actual_cap {a : O} (ea : (ω : O)^a=a) :
    nonEpsilonCap (a^ω)=a^ω+(a+1) := by
  have ap := epsilon_pos ea
  rw [epsilon_omega_power_as_power ea,nonEpsilonCap_of_power (mul_pos ap omega0_pos)]
  congr 1
  have H := trailingPower_of_pure_term (a+1) (n:=1) (by decide)
  simpa only [Nat.cast_one,mul_one,←epsilon_mul_omega_as_power ea] using H

/-- The exact outgoing edge reaches its cap, including the extra unit
beyond the source. -/
theorem original_omega_power_exact_row (hR : presents (· ≤ 1) true R) {a b : O}
    (ea : (ω : O)^a=a) :
    R 1 (a^ω) b ↔ a^ω≤b ∧ b≤a^ω+(a+1) := by
  have notE : (ω : O)^(a^ω)≠a^ω := fun e=>
    (lt_irrefl (a^ω)) (epsilon_omega_power_lt_next_epsilon ea e (epsilon_lt_omega_power ea))
  rw [rowOne_iff_nonEpsilonCap hR notE,omega_power_actual_cap ea]

/-- The image of the sentinel need not itself be a canonical power.
A preserved row reaching through the copied source plus one still
forces the correct lower bound. -/
theorem omega_power_sentinel_lower (hR : presents (· ≤ 1) true R) {a b : O}
    (ea : (ω : O)^a=a) (ab : a<b)
    (edge : R 1 b (b+(a+1))) : a^ω≤b := by
  by_cases eb : (ω : O)^b=b
  · exact (epsilon_omega_power_lt_next_epsilon ea eb ab).le
  · have cap := ((rowOne_iff_nonEpsilonCap hR eb).mp edge).2
    by_cases h : ∃ x : O, 0<x ∧ b=(ω : O)^x
    · obtain ⟨x,xp,g⟩ := h
      rw [g,nonEpsilonCap_of_power xp] at cap
      have small : a+1≤trailingPower x :=
        (isNormal_add_right ((ω:O)^x)).strictMono.le_iff_le.mp cap
      have dv := (powOmega_dvd_trailingPower_iff xp (a+1)).mpr small
      have low := Ordinal.le_of_dvd xp.ne' dv
      rw [←epsilon_mul_omega_as_power ea] at low
      rw [g,epsilon_omega_power_as_power ea]
      exact opow_le_opow_right omega0_pos low
    · have no : nonEpsilonCap b=b := by simp [nonEpsilonCap,h]
      rw [no] at cap
      exact ((lt_add_of_pos_right b (zero_lt_one.trans_le le_add_self)).not_ge cap).elim

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_power_exact_row
#print axioms LogicUnity.CrossRepo.omega_power_sentinel_lower
