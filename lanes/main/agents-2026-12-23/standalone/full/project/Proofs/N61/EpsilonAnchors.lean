-- Origin: logic-lineages, module Proofs.N61.EpsilonAnchors; 6 of 76 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import OriginalProblems.Patterns

/-! # EpsilonAnchors

1 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`epsilon_in_range`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem epsilon_in_range {a : Ord} (ha : (ω : Ord)^a=a) : a ∈ Set.range (veblen 1) := by
  apply (mem_range_veblen one_ne_zero).mpr
  intro b hb
  have H : b=0 := Order.lt_one_iff.mp hb
  rw [H,veblen_zero_apply]
  exact ha

end Proofs.N61
