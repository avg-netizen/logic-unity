import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.CrossRepo.RoadFoothillsSums

/-!
# Sets of ordinals closed under sums and `x ↦ ω ^ x`: the wild ones

All members lie from `ε₀` on, and `ε₀` is a member. Then a last summand `1` is seen, since
`ε₀` swallows it, but no member measures it.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsExp

open Ordinal RoadFoothillsSums

theorem eps_lt : ε₀ < ε_ (1 : Ordinal.{0}) := veblen_right_strictMono 1 zero_lt_one

/-- `ε₀ * q` for `q ≠ 0`, and `ε₀ * (ω * p + a) + 1` for `p ≠ 0`, `a ∈ D`; all below `ε₁`. -/
def Mem (D : Set ℕ) (x : Ordinal.{0}) : Prop :=
  x < ε_ 1 ∧ ∃ (q : Ordinal.{0}) (t : ℕ), q ≠ 0 ∧ x = ε₀ * q + t ∧
    (t = 0 ∨ (t = 1 ∧ ∃ (p : Ordinal.{0}) (a : ℕ), p ≠ 0 ∧ a ∈ D ∧ q = ω * p + a))

theorem eps_absorb (t : ℕ) {q : Ordinal.{0}} (hq : q ≠ 0) (r : Ordinal.{0}) :
    (t : Ordinal.{0}) + (ε₀ * q + r) = ε₀ * q + r := by
  have h1 : (t : Ordinal.{0}) < ω ^ ε₀ := by
    rw [omega0_opow_epsilon]; exact natCast_lt_epsilon t 0
  refine add_of_omega0_opow_le h1 ?_
  rw [omega0_opow_epsilon]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le)
  calc ε₀ = ε₀ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hq)) _

theorem uniq {b q q' r r' : Ordinal.{0}} (hr : r < b) (hr' : r' < b)
    (h : b * q + r = b * q' + r') : q = q' ∧ r = r' := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le hr).ne'
  have h1 := congrArg (· / b) h
  have h2 := congrArg (· % b) h
  simp only [mul_add_div _ hb, Ordinal.div_eq_zero_of_lt hr, Ordinal.div_eq_zero_of_lt hr',
    add_zero] at h1
  simp only [mul_add_mod_self, mod_eq_of_lt hr, mod_eq_of_lt hr'] at h2
  exact ⟨h1, h2⟩

theorem lt_eps_one_add {x y : Ordinal.{0}} (hx : x < ε_ 1) (hy : y < ε_ 1) : x + y < ε_ 1 := by
  have h := isPrincipal_add_omega0_opow (ε_ 1)
  rw [omega0_opow_epsilon] at h
  exact h hx hy

/-- Closed under sums. -/
theorem mem_add {D : Set ℕ} {x y : Ordinal.{0}} (hx : Mem D x) (hy : Mem D y) :
    Mem D (x + y) := by
  obtain ⟨hx1, q, t, hq, rfl, -⟩ := hx
  obtain ⟨hy1, q', t', hq', rfl, h⟩ := hy
  refine ⟨lt_eps_one_add hx1 hy1, q + q', t', ?_, ?_, ?_⟩
  · exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hq) (le_add_of_nonneg_right zero_le)).ne'
  · rw [add_assoc, eps_absorb t hq', mul_add, add_assoc]
  · rcases h with h | ⟨h1, p, a, hp, ha, rfl⟩
    · exact Or.inl h
    · obtain ⟨b, hb⟩ := lt_omega0.1 (mod_lt q omega0_ne_zero)
      refine Or.inr ⟨h1, q / ω + p, a, ?_, ha, ?_⟩
      · exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hp) le_add_self).ne'
      · have h2 : (b : Ordinal.{0}) + ω * p = ω * p := by
          have h3 : (b : Ordinal.{0}) < ω ^ (1 : Ordinal.{0}) := by
            rw [opow_one]; exact natCast_lt_omega0 b
          refine add_of_omega0_opow_le h3 ?_
          rw [opow_one]
          calc ω = ω * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hp)) _
        conv_lhs => rw [← div_add_mod q ω, hb]
        rw [add_assoc, ← add_assoc (b : Ordinal.{0}), h2, mul_add, add_assoc]

theorem eps_le {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) : ε₀ ≤ x := by
  obtain ⟨-, q, t, hq, rfl, -⟩ := hx
  refine le_trans ?_ (le_add_of_nonneg_right zero_le)
  calc ε₀ = ε₀ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hq)) _

/-- Closed under `x ↦ ω ^ x`. -/
theorem mem_exp {D : Set ℕ} {x : Ordinal.{0}} (hx : Mem D x) : Mem D (ω ^ x) := by
  refine ⟨?_, ω ^ (x - ε₀), 0, (opow_pos _ omega0_pos).ne', ?_, Or.inl rfl⟩
  · rw [← omega0_opow_epsilon 1]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx.1
  · conv_lhs => rw [← Ordinal.add_sub_cancel_of_le (eps_le hx), opow_add, omega0_opow_epsilon]
    simp

theorem mem_eps (D : Set ℕ) : Mem D ε₀ :=
  ⟨eps_lt, 1, 0, one_ne_zero, by simp, Or.inl rfl⟩

/-- `x` has a partner above it that `s` identifies with it. -/
def Dbl (M : Ordinal.{0} → Prop) (s x : Ordinal.{0}) : Prop := ∃ x', M x' ∧ x < x' ∧ x + s = x' + s

/-- An existential statement about order, sums and the graph of `x ↦ ω ^ x`. -/
def Shows (M : Ordinal.{0} → Prop) (n : ℕ) : Prop :=
  ∃ s x, M s ∧ M x ∧ ω ^ s = s ∧ Dbl M s x ∧ Dbl M s (x + s * n)

theorem dbl_iff {D : Set ℕ} {q : Ordinal.{0}} {t : ℕ} (hq : q ≠ 0) (hx : ε₀ * q + t < ε_ 1) :
    Dbl (Mem D) ε₀ (ε₀ * q + t) ↔
      t = 0 ∧ ∃ (p : Ordinal.{0}) (a : ℕ), p ≠ 0 ∧ a ∈ D ∧ q = ω * p + a := by
  have hs : ∀ (q : Ordinal.{0}) (t : ℕ), ε₀ * q + t + ε₀ = ε₀ * (q + 1) + (0 : ℕ) := by
    intro q t
    have := eps_absorb t one_ne_zero 0
    rw [mul_one, add_zero] at this
    rw [add_assoc, this, mul_add, mul_one, Nat.cast_zero, add_zero]
  have h1 : (1 : Ordinal.{0}) < ε₀ := by exact_mod_cast natCast_lt_epsilon 1 0
  constructor
  · rintro ⟨_, ⟨-, q', t', -, rfl, h⟩, hlt, he⟩
    rw [hs, hs] at he
    have h2 := (uniq (natCast_lt_epsilon 0 0) (natCast_lt_epsilon 0 0) he).1
    have h3 : q = q' := by simpa using h2
    subst h3
    have h4 : t < t' := by exact_mod_cast (add_lt_add_iff_left _).1 hlt
    rcases h with h | ⟨h, h5⟩
    · omega
    · exact ⟨by omega, h5⟩
  · rintro ⟨rfl, h⟩
    refine ⟨ε₀ * q + (1 : ℕ), ⟨?_, q, 1, hq, rfl, Or.inr ⟨rfl, h⟩⟩, ?_, by rw [hs, hs]⟩
    · refine lt_eps_one_add ?_ (natCast_lt_epsilon 1 1)
      simpa using hx
    · exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 Nat.zero_lt_one)

theorem shows_iff {D : Set ℕ} {n : ℕ} :
    Shows (Mem D) n ↔ ∃ a ∈ D, a + n ∈ D := by
  have hstep : ∀ (q : Ordinal.{0}), ε₀ * q + (0 : ℕ) + ε₀ * n = ε₀ * (q + n) + (0 : ℕ) := by
    intro q; rw [Nat.cast_zero, add_zero, add_zero, mul_add]
  have hlt : ∀ q : Ordinal.{0}, ε₀ * q + (0 : ℕ) < ε_ 1 → ε₀ * (q + n) + (0 : ℕ) < ε_ 1 := by
    intro q hq
    rw [← hstep]
    refine lt_eps_one_add hq ?_
    have h0 : ε₀ * (n : Ordinal.{0}) < ω ^ (Order.succ ε₀) := by
      rw [opow_succ, omega0_opow_epsilon]
      exact (mul_lt_mul_iff_right₀ (epsilon_pos 0)).2 (natCast_lt_omega0 n)
    refine h0.trans_le ?_
    rw [← omega0_opow_epsilon 1]
    exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt (eps_lt))
  constructor
  · rintro ⟨s, x, hs, hx, hfix, h1, h2⟩
    have hs0 : s = ε₀ := by
      refine le_antisymm (not_lt.1 fun h => ?_) (eps_le hs)
      have h5 : ε_ 1 = nfp (fun a => ω ^ a) (Order.succ ε₀) := by
        rw [← epsilon_succ_eq_nfp, Order.succ_eq_add_one, zero_add]
      have h6 : ε_ 1 ≤ s := by
        rw [h5]
        exact nfp_le_fp (fun _ _ hab => opow_le_opow_right omega0_pos hab)
          (Order.succ_le_of_lt h) hfix.le
      exact absurd hs.1 (not_lt.2 h6)
    subst hs0
    obtain ⟨hx1, q, t, hq, rfl, -⟩ := hx
    obtain ⟨rfl, p, a, hp, ha, rfl⟩ := (dbl_iff hq hx1).1 h1
    rw [hstep] at h2
    have hq' : ω * p + (a : Ordinal.{0}) + n ≠ 0 :=
      (lt_of_lt_of_le (pos_iff_ne_zero.2 hq) (le_add_of_nonneg_right zero_le)).ne'
    obtain ⟨-, p', b, -, hb, he⟩ := (dbl_iff hq' (hlt _ hx1)).1 h2
    rw [add_assoc, ← Nat.cast_add] at he
    have h3 := (uniq (natCast_lt_omega0 _) (natCast_lt_omega0 _) he).2
    have h4 : a + n = b := by exact_mod_cast h3
    exact ⟨a, ha, h4 ▸ hb⟩
  · rintro ⟨a, ha, hb⟩
    have hq : ω * 1 + (a : Ordinal.{0}) ≠ 0 :=
      (lt_of_lt_of_le (mul_pos omega0_pos one_pos) (le_add_of_nonneg_right zero_le)).ne'
    have hq' : ω * 1 + (a : Ordinal.{0}) + n ≠ 0 :=
      (lt_of_lt_of_le (pos_iff_ne_zero.2 hq) (le_add_of_nonneg_right zero_le)).ne'
    have hx : ε₀ * (ω * 1 + (a : Ordinal.{0})) + (0 : ℕ) < ε_ 1 := by
      have h0 : ε₀ * (ω * 1 + (a : Ordinal.{0})) < ω ^ (Order.succ (Order.succ ε₀)) := by
        rw [opow_succ, opow_succ, omega0_opow_epsilon, mul_assoc]
        refine (mul_lt_mul_iff_right₀ (epsilon_pos 0)).2 ?_
        have h5 : (ω : Ordinal.{0}) * 1 + a < ω * (1 + 1) := by
          rw [mul_add ω 1 1]
          refine (add_lt_add_iff_left _).2 ?_
          rw [mul_one]; exact natCast_lt_omega0 a
        refine h5.trans_le (mul_le_mul_right ?_ _)
        have : ((2 : ℕ) : Ordinal.{0}) ≤ ω := (natCast_lt_omega0 2).le
        rwa [one_add_one_eq_two]
      rw [Nat.cast_zero, add_zero]
      refine h0.trans_le ?_
      rw [← omega0_opow_epsilon 1]
      refine opow_le_opow_right omega0_pos ?_
      have h6 : ε₀ < ε_ 1 := eps_lt
      have h7 : Order.succ ε₀ < ε_ 1 := by
        rw [Order.succ_eq_add_one]
        exact lt_eps_one_add h6 (by exact_mod_cast natCast_lt_epsilon 1 1)
      exact Order.succ_le_of_lt h7
    refine ⟨ε₀, ε₀ * (ω * 1 + (a : Ordinal.{0})) + (0 : ℕ), mem_eps D,
      ⟨hx, _, 0, hq, rfl, Or.inl rfl⟩, omega0_opow_epsilon 0,
      (dbl_iff hq hx).2 ⟨rfl, 1, a, one_ne_zero, ha, rfl⟩, ?_⟩
    rw [hstep]
    refine (dbl_iff hq' (hlt _ hx)).2 ⟨rfl, 1, a + n, one_ne_zero, hb, ?_⟩
    rw [add_assoc, ← Nat.cast_add]

/-- Two positions for every `l ∈ P`, at distance `K (g l)`. -/
def pairs (Q : Set ℕ) (g : ℕ → ℕ) : Set ℕ := {a | ∃ l ∈ Q, a = N l ∨ a = N l + K (g l)}

theorem pairs_iff {Q : Set ℕ} {g : ℕ → ℕ} (hg : ∀ l, g l ≤ l) (j : ℕ) :
    (∃ a ∈ pairs Q g, a + K j ∈ pairs Q g) ↔ ∃ l ∈ Q, g l = j := by
  constructor
  · rintro ⟨a, ⟨i, hi, hx⟩, ⟨m, hm, hy⟩⟩
    have hKj := K_pos j
    have c1 := K_strictMono.monotone (hg i)
    have c2 := K_strictMono.monotone (hg m)
    have b1 := K_le i; have b2 := K_le m
    have p1 := N_pos i; have p2 := N_pos m
    have him : i ≤ m := by
      by_contra h
      have := (N_step m).trans (N_mono (not_le.1 h)); omega
    rcases Nat.lt_or_ge i m with h | h
    · exfalso
      obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      have hp : N i ≤ N p := N_mono (by omega)
      have hs := N_step p
      have hKp : K (p + 1) = 4 * N p := rfl
      have pp := N_pos p
      rcases Nat.lt_or_ge (p + 1) j with hj | hj
      · have := K_lt hj; omega
      · have : K j ≤ K (p + 1) := K_strictMono.monotone hj
        omega
    · have : i = m := le_antisymm him h
      subst this
      exact ⟨i, hi, K_strictMono.injective (by omega)⟩
  · rintro ⟨l, h, rfl⟩
    exact ⟨N l, ⟨l, h, Or.inl rfl⟩, ⟨l, h, Or.inr rfl⟩⟩

/-- Continuum many kinds of sets closed under sums and `x ↦ ω ^ x`. -/
theorem wild (Q : Set ℕ) :
    ∃ M : Ordinal.{0} → Prop, (∀ x y, M x → M y → M (x + y)) ∧ (∀ x, M x → M (ω ^ x)) ∧
      ∀ l, Shows M (K l) ↔ l ∈ Q :=
  ⟨Mem (pairs Q id), fun _ _ => mem_add, fun _ => mem_exp, fun l =>
    shows_iff.trans ((pairs_iff (fun _ => le_rfl) l).trans (by simp))⟩

/-- The same with a set of positions that is decidable whenever `h` is computable. -/
theorem wild_range (h : ℕ → ℕ) (j : ℕ) :
    Shows (Mem (pairs {p | h p.unpair.2 = p.unpair.1} (fun p => p.unpair.1))) (K j) ↔
      j ∈ Set.range h := by
  refine shows_iff.trans ((pairs_iff (fun p => Nat.unpair_left_le p) j).trans ?_)
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp⟩
  · rintro ⟨s, rfl⟩; exact ⟨Nat.pair (h s) s, by simp, by simp⟩

end LogicUnity.CrossRepo.RoadFoothillsExp

#print axioms LogicUnity.CrossRepo.RoadFoothillsExp.wild
#print axioms LogicUnity.CrossRepo.RoadFoothillsExp.wild_range
