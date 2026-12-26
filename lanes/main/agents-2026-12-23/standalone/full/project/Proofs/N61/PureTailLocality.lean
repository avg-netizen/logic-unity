-- Origin: logic-lineages, module Proofs.N61.PureTailLocality; 7 of 192 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.AdditiveSuccessor

/-! # PureTailLocality

2 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`pure_row_one_zero_diag`, `LocalFirstAgreement`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

theorem pure_row_one_zero_diag {R : Rows} {A : ℕ→Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (y : Ord) : R 1 0 y ↔ y=0 := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ row_reflexive hR Nat.one_pos h1 0⟩
  by_contra! e
  exact (lt_irrefl _) (positive_of_strict_rowOne hR h1 (pos_of_ne_zero e) h)

def LocalFirstAgreement (R S : Rows) (L τ : Ord) : Prop :=
  ∀ q<τ, ∀ p, 0<p → (R 1 (L+p) (L+q) ↔ S 1 p q)

end Proofs.N61
