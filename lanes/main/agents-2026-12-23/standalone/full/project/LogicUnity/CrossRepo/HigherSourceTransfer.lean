-- Origin: logic-unity, module LogicUnity.CrossRepo.HigherSourceTransfer; 18 of 80 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-11.
import Proofs.Dec8.IV6HigherBandCaps

/-! # HigherSourceTransfer

2 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo:
`incoming_all_levels`.
-/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {R S : Rows} {A : ℕ → Prop}

/-- With cofinally many predecessors of one epsilon target, *each*
proper predecessor belongs to every finite level. The induction advances
by inserting another predecessor strictly between it and the target. -/
theorem incoming_all_levels (hS : presents (· ≤ 1) true S) {a : O}
    (ea : (ω : O)^a = a)
    (cof : ∀ p < a, ∃ x < a, p < x ∧ S 1 x a) :
    ∀ x < a, S 1 x a → x ∈ allEpsLevels S := by
  have H (n : ℕ) : ∀ x < a, S 1 x a → x ∈ level S n := by
    induction n with
    | zero =>
      intro x xa hit
      exact (reach_level_raises hS 0 xa ea hit).1
    | succ n ih =>
      intro x xa hit
      obtain ⟨y,ya,xy,hy⟩ := cof x xa
      exact reach_level_raises hS n xy (ih y ya hy) (rowOne_between hS le_rfl xy.le ya.le hit)
  exact fun x xa hit n => H n x xa hit

end LogicUnity.CrossRepo
