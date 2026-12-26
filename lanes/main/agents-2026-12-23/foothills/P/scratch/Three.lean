import LogicUnity.CrossRepo.RoadFoothillsAlternation

/-!
# Three universal quantifiers over points

The rest `v` in `RoadFoothillsAlternation.Prog` is not needed: that the exponent after `u + ω ^ p`
is `q` can be said by two comparisons.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsThree

open Ordinal RoadFoothillsTerms RoadFoothillsAlternation

/-- As `Prog`, with three universal quantifiers. -/
def Prog3 (δ : Ordinal.{0}) (n : ℕ) (P z : Ordinal.{0}) : Prop :=
  z < δ ∧ (∃ w < δ, w < ω ^ P ∧ z = ω ^ P + w) ∧ (∃ w < δ, z = w + 1) ∧
    ∀ u < δ, ∀ p < δ, ∀ q < δ, q ≤ p → u + ω ^ p + ω ^ q ≤ z → z < u + ω ^ p + ω ^ (q + 1) →
      p = ω + q + n

theorem prog3_iff {δ : Ordinal.{0}} {n : ℕ} (hn : 1 ≤ n) (P z : Ordinal.{0}) :
    Prog3 δ n P z ↔ Prog δ n P z := by
  constructor
  · rintro ⟨hz, h1, h2, h⟩
    refine ⟨hz, h1, h2, fun u hu p hp q hq v hv hqp hvq e => h u hu p hp q hq hqp ?_ ?_⟩
    · rw [e]; exact le_add_of_nonneg_right zero_le
    · rw [e, add_assoc _ (ω ^ q)]
      exact (add_lt_add_iff_left _).2 (by simpa using tail_lt (le_refl q) hvq)
  · rintro ⟨hz, h1, h2, h⟩
    refine ⟨hz, h1, h2, fun u hu p hp q hq hqp e1 e2 => ?_⟩
    obtain ⟨v, rfl⟩ := exists_add_of_le e1
    have hvz : v < δ := le_add_self.trans_lt hz
    by_cases hv : v < ω ^ q
    · exact h u hu p hp q hq v hvz hqp hv rfl
    · exfalso
      have hq0 : ω ^ q ≠ 0 := (opow_pos _ omega0_pos).ne'
      have hv' : v < ω ^ q * ω := by
        rw [add_assoc _ (ω ^ q), add_lt_add_iff_left, opow_add, opow_one] at e2
        exact le_add_self.trans_lt e2
      obtain ⟨c, hc⟩ := lt_omega0.1 ((lt_mul_iff_div_lt hq0).1 hv')
      have hc0 : c ≠ 0 := by
        rintro rfl
        have h0 := div_add_mod v (ω ^ q)
        rw [hc, Nat.cast_zero, mul_zero, zero_add] at h0
        exact hv (h0 ▸ mod_lt v hq0)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
      have e3 : v = ω ^ q * ((k + 1 : ℕ) : Ordinal.{0}) + v % ω ^ q := by
        conv_lhs => rw [← div_add_mod v (ω ^ q), hc]
      have e4 : u + ω ^ p + ω ^ q + v =
          (u + ω ^ p + ω ^ q * (k : Ordinal.{0})) + ω ^ q + ω ^ q + v % ω ^ q := by
        have e5 : ω ^ q + ω ^ q * ((k + 1 : ℕ) : Ordinal.{0}) =
            ω ^ q * (k : Ordinal.{0}) + ω ^ q + ω ^ q := by
          have : (1 : Ordinal.{0}) + ((k + 1 : ℕ) : Ordinal.{0}) = k + 1 + 1 := by
            have : 1 + (k + 1) = k + 1 + 1 := by omega
            exact_mod_cast this
          calc _ = ω ^ q * (1 + ((k + 1 : ℕ) : Ordinal.{0})) := by rw [mul_add, mul_one]
            _ = _ := by rw [this, mul_add, mul_add, mul_one]
        conv_lhs => rw [e3]
        rw [← add_assoc, add_assoc (u + ω ^ p) (ω ^ q), e5]
        simp only [add_assoc]
      have hu' : u + ω ^ p + ω ^ q * (k : Ordinal.{0}) < δ := by
        refine lt_of_le_of_lt ?_ hz
        rw [e4]; simp only [add_assoc]
        exact add_le_add_right (add_le_add_right (le_add_of_nonneg_right zero_le) _) _
      have h3 := h _ hu' q hq q hq (v % ω ^ q) ((mod_le _ _).trans_lt hvz) le_rfl
        (mod_lt _ hq0) e4
      have h4 : q < ω + q + n := (le_add_self : q ≤ ω + q).trans_lt
        (lt_add_of_pos_right _ (by exact_mod_cast hn))
      exact absurd h3 h4.ne

/-- **Three universal quantifiers over points define multiplication**, with order, sums and
`x ↦ ω ^ x`, below any epsilon number. -/
theorem mul_iff_three (o : Ordinal.{0}) {n : ℕ} (hn : 1 ≤ n) (m k : ℕ) :
    (∃ L < ε_ o, ∃ z z', (∀ y < ε_ o, y + 1 ≠ L) ∧ Prog3 (ε_ o) n (L + k) z ∧
      Prog3 (ε_ o) 1 (L + m) z') ↔ k = n * m := by
  simp only [prog3_iff hn, prog3_iff le_rfl]
  exact mul_iff_epsilon o hn m k

end LogicUnity.CrossRepo.RoadFoothillsThree

#print axioms LogicUnity.CrossRepo.RoadFoothillsThree.mul_iff_three
