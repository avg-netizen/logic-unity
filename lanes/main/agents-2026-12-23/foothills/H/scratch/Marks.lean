import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Marks in sets of ordinals closed under addition

The members with leading exponent `i ≥ 1` have a leading coefficient that is a sum of copies
of `q i` and `q i + 1`. The least one, `ω ^ i * q i`, is marked. A mark swallows every smaller
member, but a member above it shows the number `q i`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsMarks

open Ordinal

/-- The allowed leading coefficients. -/
def Lead (q : ℕ → ℕ) (i c : ℕ) : Prop := 0 < c ∧ (i = 0 ∨ ∃ a b, c = a * q i + b * (q i + 1))

def carrier (q : ℕ → ℕ) : Set Ordinal.{0} :=
  {x | x = 0 ∨ ∃ (i c : ℕ) (r : Ordinal.{0}), Lead q i c ∧ r < ω ^ (i : Ordinal.{0}) ∧
    x = ω ^ (i : Ordinal.{0}) * c + r}

theorem lt_next {i r : Ordinal.{0}} (c : ℕ) (hr : r < ω ^ i) : ω ^ i * c + r < ω ^ Order.succ i := by
  rw [opow_succ]
  refine lt_of_lt_of_le ((add_lt_add_iff_left _).2 hr) ?_
  have h : ((c + 1 : ℕ) : Ordinal.{0}) = c + 1 := by push_cast; rfl
  calc ω ^ i * c + ω ^ i = ω ^ i * ((c + 1 : ℕ) : Ordinal.{0}) := by rw [h, mul_add, mul_one]
    _ ≤ _ := mul_le_mul_right (natCast_lt_omega0 _).le _

theorem le_lead {i : Ordinal.{0}} {c : ℕ} (r : Ordinal.{0}) (hc : 0 < c) :
    ω ^ i ≤ ω ^ i * c + r := by
  refine le_trans ?_ (le_add_of_nonneg_right zero_le)
  have h : ((1 : ℕ) : Ordinal.{0}) ≤ c := Nat.cast_le.2 hc
  calc ω ^ i = ω ^ i * ((1 : ℕ) : Ordinal.{0}) := by simp
    _ ≤ _ := mul_le_mul_right h _

/-- A smaller leading exponent is swallowed. -/
theorem swallow {i j r : Ordinal.{0}} {c d : ℕ} (s : Ordinal.{0}) (hij : i < j) (hr : r < ω ^ i)
    (hd : 0 < d) : ω ^ i * c + r + (ω ^ j * d + s) = ω ^ j * d + s :=
  add_of_omega0_opow_le ((lt_next c hr).trans_le
    (opow_le_opow_right omega0_pos (Order.succ_le_of_lt hij))) (le_lead s hd)

theorem same {i r : Ordinal.{0}} {c d : ℕ} (s : Ordinal.{0}) (hr : r < ω ^ i) (hd : 0 < d) :
    ω ^ i * c + r + (ω ^ i * d + s) = ω ^ i * ((c + d : ℕ) : Ordinal.{0}) + s := by
  rw [add_assoc, add_of_omega0_opow_le hr (le_lead s hd), ← add_assoc, ← mul_add, ← Nat.cast_add]

/-- The set, closed under addition; it contains `1`. -/
def mon (q : ℕ → ℕ) : AddSubmonoid Ordinal.{0} where
  carrier := carrier q
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨i, c, r, hc, hr, rfl⟩) hy
    · rwa [zero_add]
    rcases hy with rfl | ⟨j, d, s, hd, hs, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨i, c, r, hc, hr, rfl⟩
    rcases lt_trichotomy i j with h | rfl | h
    · rw [swallow s (Nat.cast_lt.2 h) hr hd.1]; exact Or.inr ⟨j, d, s, hd, hs, rfl⟩
    · refine Or.inr ⟨i, c + d, s, ⟨by have := hc.1; omega, ?_⟩, hs, same s hr hd.1⟩
      rcases hc.2 with h | ⟨a, b, h⟩
      · exact Or.inl h
      · rcases hd.2 with h' | ⟨a', b', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨a + a', b + b', by rw [h, h']; ring⟩
    · refine Or.inr ⟨i, c, r + (ω ^ (j : Ordinal.{0}) * d + s), hc, ?_, by rw [add_assoc]⟩
      refine isPrincipal_add_omega0_opow _ hr ((lt_next d hs).trans_le ?_)
      exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt (Nat.cast_lt.2 h))

theorem one_mem (q : ℕ → ℕ) : (1 : Ordinal.{0}) ∈ mon q :=
  Or.inr ⟨0, 1, 0, ⟨Nat.one_pos, Or.inl rfl⟩, by simp, by simp⟩

/-- The marks. -/
noncomputable def mark (q : ℕ → ℕ) (i : ℕ) : Ordinal.{0} := ω ^ (i : Ordinal.{0}) * (q i : ℕ)

theorem mark_mem {q : ℕ → ℕ} (hq : ∀ i, 2 ≤ q i) (i : ℕ) : mark q i ∈ mon q :=
  Or.inr ⟨i, q i, 0, ⟨by have := hq i; omega, Or.inr ⟨1, 0, by ring⟩⟩, opow_pos _ omega0_pos,
    by rw [add_zero]; rfl⟩

theorem lead_ge {q : ℕ → ℕ} {i c : ℕ} (hi : i ≠ 0) (h : Lead q i c) : q i ≤ c := by
  obtain ⟨h0, h | ⟨a, b, h⟩⟩ := h
  · exact absurd h hi
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · omega
      · nlinarith
    · nlinarith

/-- From below all marks look alike: a mark swallows every smaller member. -/
theorem below {q : ℕ → ℕ} (hq : ∀ i, 2 ≤ q i) {i : ℕ} (hi : i ≠ 0) {a : Ordinal.{0}}
    (ha : a ∈ mon q) (hlt : a < mark q i) : a + mark q i = mark q i := by
  rcases ha with rfl | ⟨j, c, r, hc, hr, rfl⟩
  · rw [zero_add]
  have hq0 : 0 < q i := by have := hq i; omega
  have hji : j < i := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · have h1 := lt_next (i := (i : Ordinal.{0})) (q i) (opow_pos (i : Ordinal.{0}) omega0_pos)
      rw [add_zero] at h1
      have h2 : ω ^ Order.succ (i : Ordinal.{0}) ≤ ω ^ (j : Ordinal.{0}) :=
        opow_le_opow_right omega0_pos (Order.succ_le_of_lt (Nat.cast_lt.2 h))
      exact absurd hlt ((h1.trans_le h2).trans_le (le_lead r hc.1)).not_gt
    · refine absurd hlt (not_lt.2 (le_trans ?_ (le_add_of_nonneg_right zero_le)))
      exact mul_le_mul_right (Nat.cast_le.2 (lead_ge hi hc)) _
  have := swallow (c := c) 0 (Nat.cast_lt.2 hji) hr hq0
  simpa [mark] using this

theorem mul_nat {i r : Ordinal.{0}} {c : ℕ} (hr : r < ω ^ i) (hc : 0 < c) (n : ℕ) :
    (n + 1) • (ω ^ i * c + r) = ω ^ i * (((n + 1) * c : ℕ) : Ordinal.{0}) + r := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, same r hr hc]; congr 3; ring

theorem uniq {b x y r s : Ordinal.{0}} (hr : r < b) (hs : s < b) (h : b * x + r = b * y + s) :
    x = y := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le hr).ne'
  have h1 := congrArg (· / b) h
  simpa only [mul_add_div _ hb, Ordinal.div_eq_zero_of_lt hr, Ordinal.div_eq_zero_of_lt hs,
    add_zero] using h1

/-- An existential statement about order, sums and the marks: some member between a mark `y`
and `y + y` is `y` times `1 + 1 / p`. -/
def Shows (q : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ i, i ≠ 0 ∧ ∃ z ∈ mon q, mark q i < z ∧ z < mark q i + mark q i ∧
    (p + 1) • z = (p + 2) • mark q i

/-- It holds exactly when `p + 1` is one of the numbers `q 1, q 2, …`. -/
theorem marks (q : ℕ → ℕ) (hq : ∀ i, 2 ≤ q i) (p : ℕ) :
    Shows q p ↔ ∃ i, i ≠ 0 ∧ q i = p + 1 := by
  have h0 : ∀ i : ℕ, (0 : Ordinal.{0}) < ω ^ (i : Ordinal.{0}) := fun i => opow_pos _ omega0_pos
  have hm : ∀ i, mark q i = ω ^ (i : Ordinal.{0}) * (q i : ℕ) + 0 := fun i => (add_zero _).symm
  have hq0 : ∀ i, 0 < q i := fun i => by have := hq i; omega
  constructor
  · rintro ⟨i, hi, z, hz, h1, h2, h3⟩
    refine ⟨i, hi, ?_⟩
    rcases hz with rfl | ⟨j, c, r, hc, hr, rfl⟩
    · exact absurd h1 not_lt_zero
    rw [hm, same 0 (h0 i) (hq0 i)] at h2
    rw [hm] at h1
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exfalso
        have h5 := (lt_next (q i + q i) (h0 i)).trans_le
          (opow_le_opow_right omega0_pos (Order.succ_le_of_lt (Nat.cast_lt.2 h)))
        exact absurd h2 (h5.trans_le (le_lead r hc.1)).not_gt
      · exact h
      · exfalso
        have h5 := (lt_next c hr).trans_le
          (opow_le_opow_right omega0_pos (Order.succ_le_of_lt (Nat.cast_lt.2 h)))
        exact absurd h1 (h5.trans_le (le_lead 0 (hq0 i))).not_gt
    subst hij
    rw [hm, mul_nat hr hc.1, mul_nat (h0 i) (hq0 i)] at h3
    have h4 : (p + 1) * c = (p + 1 + 1) * q i := by exact_mod_cast uniq hr (h0 i) h3
    have h5 : c < q i + q i := by
      by_contra h
      refine absurd h2 (not_lt.2 ?_)
      rw [add_zero]
      exact (mul_le_mul_right (Nat.cast_le.2 (not_lt.1 h)) _).trans (le_add_of_nonneg_right zero_le)
    have h6 := hq0 i
    have h7 : c = q i + 1 := by
      obtain ⟨-, h | ⟨a, b, h⟩⟩ := hc
      · exact absurd h hi
      · have h8 : a + b < 2 := by
          by_contra h9
          have : 2 * q i ≤ (a + b) * q i := Nat.mul_le_mul_right _ (not_lt.1 h9)
          nlinarith
        have h9 : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
        rcases h9 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : 0 < (p + 1 + 1) * q i := by positivity
          rw [← h4, h] at this; omega
        · exfalso
          have : c = q i := by omega
          rw [this] at h4
          nlinarith
        · omega
    rw [h7] at h4
    nlinarith
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ω ^ (i : Ordinal.{0}) * ((q i + 1 : ℕ) : Ordinal.{0}) + 0,
      Or.inr ⟨i, q i + 1, 0, ⟨by omega, Or.inr ⟨0, 1, by ring⟩⟩, h0 i, rfl⟩, ?_, ?_, ?_⟩
    · rw [add_zero]
      exact (mul_lt_mul_iff_right₀ (h0 i)).2 (Nat.cast_lt.2 (Nat.lt_succ_self _))
    · rw [hm, same 0 (h0 i) (hq0 i), add_zero, add_zero]
      refine (mul_lt_mul_iff_right₀ (h0 i)).2 (Nat.cast_lt.2 ?_)
      have := hq i; omega
    · rw [hm, mul_nat (h0 i) (by omega), mul_nat (h0 i) (hq0 i), h]
      congr 3; ring

end LogicUnity.CrossRepo.RoadFoothillsMarks

#print axioms LogicUnity.CrossRepo.RoadFoothillsMarks.marks
#print axioms LogicUnity.CrossRepo.RoadFoothillsMarks.below
