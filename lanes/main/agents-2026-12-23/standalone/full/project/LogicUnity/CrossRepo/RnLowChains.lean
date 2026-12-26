-- Origin: logic-unity, module LogicUnity.CrossRepo.RnLowChains; 25 of 150 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns
import R1Calculator.ForestWeights

/-! # RnLowChains

2 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnLowChains:
`note_repr_lt_epsilon`, `chainForest`.
-/

namespace LogicUnity.CrossRepo.RnLowChains

open Ordinal OriginalProblems.Patterns R1Calculator R1Calculator.OrderedForest

/-- Every raw finite Cantor-normal-form expression denotes an ordinal below ε₀.
Normality is unnecessary for this upper bound. -/
theorem note_repr_lt_epsilon : ∀ a : ONote, a.repr < (ε₀ : Ord)
  | .zero => epsilon_pos 0
  | .oadd e n a => by
      have he := note_repr_lt_epsilon e
      have ha := note_repr_lt_epsilon a
      have hp : IsPrincipal (· + ·) (ε₀ : Ord) := by
        simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (ε₀ : Ord)
      have hpow : (ω : Ord) ^ e.repr < ε₀ := by
        have h := (opow_lt_opow_iff_right one_lt_omega0).2 he
        simpa only [omega0_opow_epsilon] using h
      have hmul : ∀ k : ℕ, (ω : Ord) ^ e.repr * (k : Ord) < ε₀ := by
        intro k
        induction k with
        | zero => simpa only [Nat.cast_zero, mul_zero] using epsilon_pos (0 : Ord)
        | succ k ih =>
            rw [Nat.cast_succ, mul_add_one]
            exact hp ih hpow
      change (ω : Ord) ^ e.repr * (n : ℕ) + a.repr < ε₀
      exact hp (hmul n) ha

/-- A single rooted chain with exactly `n` vertices. -/
def chainForest : ℕ → Forest
  | 0 => .nil
  | n + 1 => .cons (chainForest n) .nil

end LogicUnity.CrossRepo.RnLowChains
