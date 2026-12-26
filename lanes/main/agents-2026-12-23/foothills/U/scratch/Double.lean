import LogicUnity.CrossRepo.RoadFoothillsPlaceMod

/-!
# Over a bare stretch of fixed length, a point that reaches its double reaches everything

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

For `≤₁` over the order with the colours `x % ω ^ s`, `s < ε₀`: if `x ≠ 0` and `x ≤₁ x + x`, then `x ≤₁ β` for all `β ≥ x`. So the sentence
"some point `x ≠ 0` reaches its double and does not reach everything" is false here for every `s`. (Over sums it is true; that is not in this file.)
-/

namespace LogicUnity.CrossRepo.RoadFoothillsDouble
open Ordinal RoadFoothillBase RoadFoothillsRuleMod RoadFoothillsPlaceMod
open RoadFoothillsRule (O lt_pow pow_eps add_pow pow_mono pow_lt below_add last_unique last_exists last_lt)

variable {s : O}

/-- Below `ε₀` a reach is shorter than the last power. -/
theorem r_lt_pow {e : O} (h : e < ε₀) : r s e < ω ^ e := by
  rcases cases_e s e with h' | ⟨i, rfl, hi⟩
  · rw [r_small h']; exact opow_pos _ omega0_pos
  rw [r_add]
  rcases eq_or_ne i 0 with rfl | i0
  · rw [ρ_zero]; exact opow_pos _ omega0_pos
  · have iε := hi.trans_lt h
    have : log ω i < i := (lt_opow_iff_log_lt one_lt_omega0 i0).1 (lt_pow iε)
    exact (ρ_lt iε i0).trans_le (pow_mono ((Order.add_one_le_of_lt this).trans hi))

/-- **A point that reaches its double reaches everything.** -/
theorem double {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) {x : O} (x0 : x ≠ 0) (k : R x (x + x)) :
    ∀ β, x ≤ β → R x β := by
  intro β hβ
  rw [rule_all hs h] at k ⊢
  have ex : x = ε₀ * (x / ε₀) + x % ε₀ := (div_add_mod _ _).symm
  have hp : x % ε₀ < ε₀ := mod_lt _ eps_ne
  rcases k.2 with k' | k' | k'
  · exact absurd (add_left_cancel ((add_zero x).trans k')).symm x0
  · exact ⟨hβ, .inr (.inl k')⟩
  exfalso
  rcases eq_or_ne (x / ε₀) 0 with ν0 | ν0
  · have xε : x < ε₀ := by rw [ex, ν0, mul_zero, zero_add]; exact hp
    have k2 := k'.2.2
    have e2 : (x + x) % ε₀ = x + x := mod_eq_of_lt (add_eps xε xε)
    rw [e2, mod_eq_of_lt xε] at k2
    obtain ⟨θ, e, he⟩ := last_exists x x0
    have a1 := le_of_add_le_add_left ((rel_iff he).1 k2).2
    have a2 : ω ^ e ≤ x := by rw [he]; exact le_add_self
    exact absurd (a2.trans a1) (not_le.2 (r_lt_pow (last_lt he xε)))
  · have : x / ε₀ + 1 ≤ (x + x) / ε₀ := by
      refine (mul_le_iff_le_div eps_ne).1 ?_
      rw [mul_add_one]
      refine add_le_add (mul_div_le _ _) ?_
      exact (le_mul_left _ (pos_iff_ne_zero.2 ν0)).trans (mul_div_le _ _)
    rw [← k'.2.1] at this
    exact absurd this (not_le.2 (lt_add_one _))

/-- The sentence of the note is false over each of these bases. -/
theorem no_partial_double {R : O → O → Prop} (hs : s < ε₀) (h : Res (fun x : O => x % ω ^ s) R) :
    ¬ ∃ x : O, x ≠ 0 ∧ R x (x + x) ∧ ∃ β, x ≤ β ∧ ¬ R x β := fun ⟨_, x0, k, β, h1, h2⟩ => h2 (double hs h x0 k β h1)

#print axioms no_partial_double
end LogicUnity.CrossRepo.RoadFoothillsDouble
