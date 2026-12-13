import LogicUnity.CrossRepo.ZetaTransfiniteCaps
import Proofs.Dec8.IV6BandTermCaps

namespace LogicUnity.CrossRepo.ZetaCaps
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}

private theorem tail_at_power {a : O} : trailingPower (ω^a)=a := by
  simpa only [Nat.cast_one,mul_one] using
    (trailingPower_of_pure_term a (n:=1) Nat.one_pos)

private theorem index_omega_power_small : (ω : O)^ω < ε_ (0:O) := by
  have h := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon (0:O))
  exact h.trans_eq (omega0_opow_epsilon 0)

private theorem below_first_zeta {i : O} (h : i≤ω^ω) : i<veblen 2 0 :=
  h.trans_lt (index_omega_power_small.trans (veblen_zero_strictMono (by simp : (1:O)<2)))

theorem zeta_omegaSquared_cap {R : Rows} (hR : presents (·≤1) true R) (y : O) :
    let a := veblen 2 (ω^(2:O))
    R 1 a y ↔ a≤y ∧ y≤Triple a+2 := by
  intro a
  have low : (ω : O)^(2:O)<veblen 2 0 := below_first_zeta
    ((isNormal_opow one_lt_omega0).monotone (natCast_lt_omega0 2 |>.le))
  have below : (ω : O)^(2:O) < veblen 2 (ω^(2:O)) := low.trans_le (veblen_le_veblen_iff_right.mpr zero_le)
  have band : a≤veblen PureCut 0 := (veblenTwo_below_pure (low.trans zeta_lt_veblen_power)).le
  have base : (ω : O)^(2:O)≠0 := opow_ne_zero _ omega0_ne_zero
  have res := zeta_exact_trailing_cap hR (ω^(2:O)) y below band
  rw [tripleCap,if_neg base,tail_at_power] at res
  exact res

theorem zeta_omegaToOmega_cap {R : Rows} (hR : presents (·≤1) true R) (y : O) :
    let a := veblen 2 (ω^ω)
    R 1 a y ↔ a≤y ∧ y≤Triple a+ω := by
  intro a
  have low : (ω : O)^ω<veblen 2 0 := below_first_zeta le_rfl
  have below : (ω : O)^ω < veblen 2 (ω^ω) := low.trans_le (veblen_le_veblen_iff_right.mpr zero_le)
  have band : a≤veblen PureCut 0 := (veblenTwo_below_pure (low.trans zeta_lt_veblen_power)).le
  have base : (ω : O)^ω≠0 := opow_ne_zero _ omega0_ne_zero
  have res := zeta_exact_trailing_cap hR (ω^ω) y below band
  rw [tripleCap,if_neg base,tail_at_power] at res
  exact res

#print axioms zeta_omegaSquared_cap
#print axioms zeta_omegaToOmega_cap
end LogicUnity.CrossRepo.ZetaCaps
