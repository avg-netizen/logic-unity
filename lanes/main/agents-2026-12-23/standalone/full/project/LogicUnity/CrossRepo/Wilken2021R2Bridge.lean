-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021R2Bridge; 25 of 114 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1104, which presents the file).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import LogicUnity.CrossRepo.Wilken2021Hull

/-! # Wilken2021R2Bridge

4 of the 13 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`stdΩ`, `stdΩ_zero`, `stdΩ_succ`, `stdLadder`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-- Wilken's base ladder for `τ = 1`: `Ω₀ = 1`, `Ωₖ₊₁ = ω_{k+1}`. -/
noncomputable def stdΩ : ℕ → Ordinal.{0}
  | 0 => 1
  | k + 1 => ω_ ((k : Ordinal.{0}) + 1)

@[simp] theorem stdΩ_zero : stdΩ 0 = 1 := rfl

@[simp] theorem stdΩ_succ (k : ℕ) : stdΩ (k + 1) = ω_ ((k : Ordinal.{0}) + 1) := rfl

/-- The hypotheses of Wilken 2021 §2.1 hold for `τ = 1`. -/
theorem stdLadder : Ladder stdΩ where
  zero_pos := by simp
  principal_zero := isPrincipal_add_one
  card_ord k := by simp [ord_aleph]
  regular k := by simpa using isRegular_aleph_add_one (k : Ordinal.{0})
  aleph0_lt k := by
    simp only [stdΩ_succ, card_omega]
    rw [← aleph_zero, aleph_lt_aleph]
    exact lt_of_lt_of_le zero_lt_one (by simp)
  card_lt k := by
    cases k with
    | zero =>
      simp only [stdΩ_zero, card_one, stdΩ_succ, Nat.cast_zero, zero_add, card_omega]
      exact one_lt_aleph0.trans aleph0_lt_aleph_one
    | succ k =>
      simp only [stdΩ_succ, card_omega, aleph_lt_aleph]
      push_cast
      exact Order.lt_add_one_iff.2 le_rfl

end LogicUnity.CrossRepo.Wilken2021
