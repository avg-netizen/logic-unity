-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Upsilon; 59 of 510 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1111, which presents the file).
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-! # Wilken2021Upsilon

11 of the 57 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`IsE1`, `baseΩ`, `baseΩ_zero`, `baseLadder`, `baseΩ_one`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-- `τ ∈ E₁ = {1} ∪ E`. -/
def IsE1 (τ : Ordinal.{0}) : Prop := τ = 1 ∨ ω ^ τ = τ

/-- `max ℵ₀ |τ|`, the cardinal above which `Ω₁, Ω₂, …` are taken. -/
noncomputable def baseCard (τ : Ordinal.{0}) : Cardinal.{0} := max ℵ₀ τ.card

/-- The canonical ladder over `τ`: `Ω₀ = τ`, `Ωₖ₊₁ = (succ^[k+1] (max ℵ₀ |τ|)).ord`. -/
noncomputable def baseΩ (τ : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => τ
  | k + 1 => (Order.succ^[k + 1] (baseCard τ)).ord

@[simp] theorem baseΩ_zero (τ : Ordinal.{0}) : baseΩ τ 0 = τ := rfl

theorem baseΩ_succ (τ : Ordinal.{0}) (k : ℕ) :
    baseΩ τ (k + 1) = (Order.succ^[k + 1] (baseCard τ)).ord := rfl

theorem le_iterate_succ (c : Cardinal.{0}) (k : ℕ) : c ≤ Order.succ^[k] c := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (Order.le_succ _)

theorem aleph0_le_iterate (τ : Ordinal.{0}) (k : ℕ) : ℵ₀ ≤ Order.succ^[k] (baseCard τ) :=
  (le_max_left _ _).trans (le_iterate_succ _ k)

/-- For `τ ∈ E₁`, `baseΩ τ` satisfies the hypotheses of Wilken 2021 §2.1. -/
theorem baseLadder {τ : Ordinal.{0}} (hτ : IsE1 τ) : Ladder (baseΩ τ) where
  zero_pos := by
    rcases hτ with rfl | h
    · exact zero_lt_one
    · rw [baseΩ_zero, ← h]; exact opow_pos _ omega0_pos
  principal_zero := by
    rcases hτ with rfl | h
    · exact isPrincipal_add_one
    · show IsPrincipal (· + ·) τ
      rw [← h]; exact isPrincipal_add_omega0_opow τ
  card_ord m := by rw [baseΩ_succ, card_ord]
  regular m := by
    rw [baseΩ_succ, card_ord, Function.iterate_succ_apply']
    exact isRegular_succ (aleph0_le_iterate τ m)
  aleph0_lt m := by
    rw [baseΩ_succ, card_ord, Function.iterate_succ_apply']
    exact (aleph0_le_iterate τ m).trans_lt (Order.lt_succ _)
  card_lt m := by
    cases m with
    | zero =>
      rw [baseΩ_zero, baseΩ_succ, card_ord, Function.iterate_succ_apply',
        Function.iterate_zero_apply]
      exact (le_max_right ℵ₀ τ.card).trans_lt (Order.lt_succ (baseCard τ))
    | succ m =>
      rw [baseΩ_succ, baseΩ_succ, card_ord, card_ord, Function.iterate_succ_apply' _ (m + 1)]
      exact Order.lt_succ _

theorem iterate_succ_aleph0 (k : ℕ) : Order.succ^[k] ℵ₀ = ℵ_ (k : Ordinal.{0}) := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, aleph_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, succ_aleph, Nat.cast_succ]

theorem baseCard_of_card_le {τ : Ordinal.{0}} (h : τ.card ≤ ℵ₀) : baseCard τ = ℵ₀ :=
  max_eq_left h

/-- `baseΩ 1` is W1's standard ladder `stdΩ` (`Ω₀ = 1`, `Ωₖ₊₁ = ω_{k+1}`). -/
theorem baseΩ_one : baseΩ 1 = stdΩ := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    rw [baseΩ_succ, stdΩ_succ, baseCard_of_card_le (by rw [card_one]; exact one_le_aleph0),
      iterate_succ_aleph0, ord_aleph, Nat.cast_succ]

end LogicUnity.CrossRepo.Wilken2021
