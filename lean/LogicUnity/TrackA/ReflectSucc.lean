import LogicUnity.Lanes.OpusA.ReachEps

/-!
# LogicUnity.TrackA.ReflectSucc

A first calibration point for the upper half of the reflection side (A-R39 §8): a point
that reaches its successor, `a ≤₁ a + 1` with `a > 0`, is at least `ω^ω`.  (The oracle and
the literature put the least such point at `ω^ω`; that it is attained is not proved here.)
-/

namespace LogicUnity.TrackA

open OriginalProblems.Patterns Ordinal LogicUnity.Lanes.OpusA

theorem omega_pow_omega_le_of_reach_succ {allowed : ℕ → Prop} {R : Rows}
    (hR : presents allowed true R) (h1 : allowed 1) {a : Ordinal.{0}} (ha : 0 < a)
    (hr : R 1 a (a + 1)) : ω ^ ω ≤ a := by
  have hlt : a < a + 1 := lt_add_one a
  have hone : 1 < a := by
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 ha) with h | h
    · exact h
    · exact absurd (by rw [← h, zero_add]) (not_succ_of_reach hR h1 hr hlt 0)
  have hpow : ∀ n : ℕ, ω ^ (n : Ordinal.{0}) < a := by
    intro n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [Nat.cast_succ, opow_add, opow_one]
      exact mul_omega0_lt_of_reach hR h1 hr hlt ih
  by_contra hc
  obtain ⟨c, hc', hac⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 (not_le.1 hc)
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc'
  exact absurd (hpow n) (not_lt.2 hac.le)

#print axioms omega_pow_omega_le_of_reach_succ

end LogicUnity.TrackA
