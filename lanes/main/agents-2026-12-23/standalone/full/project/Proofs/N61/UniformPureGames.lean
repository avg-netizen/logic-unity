-- Origin: logic-lineages, module Proofs.N61.UniformPureGames; 3 of 99 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.ZeroLanguage

/-! # UniformPureGames

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`ordinal_push_empty`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

@[simp] theorem ordinal_push_empty (w : Fin 0→Ord) (v : ℕ→Ord) : push 0 w v=v := by
  funext i
  simp [push]

end Proofs.N61
