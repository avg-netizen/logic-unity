-- Origin: logic-lineages, module Proofs.N61.EpsilonTriple; 6 of 122 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.EpsilonAnchors

/-! # EpsilonTriple

1 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`epsilon_is_limit`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem epsilon_is_limit {a : Ord} (h : (ω : Ord)^a=a) : Order.IsSuccLimit a := by
  have hp : IsPrincipal (· + ·) a := h ▸ isPrincipal_add_omega0_opow _
  have hW : (ω : Ord)<a := by
    obtain ⟨i,hI⟩ := epsilon_in_range h
    exact (omega0_lt_epsilon i).trans_eq hI
  exact isSuccLimit_of_isPrincipal_add (one_lt_omega0.trans hW) hp

end Proofs.N61
