-- Origin: logic-lineages, module Proofs.Dec8.IV6PolynomialMultiplier; 3 of 231 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.EpsilonAnchors

/-! # IV6PolynomialMultiplier

1 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`omega_lt_of_epsilon`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Classical

open scoped Ordinal

theorem omega_lt_of_epsilon {a : Ord} (ha : (ω : Ord)^a=a) : ω<a := by
  obtain ⟨i,rfl⟩ := epsilon_in_range ha
  exact omega0_lt_epsilon i

end Proofs.Dec8
