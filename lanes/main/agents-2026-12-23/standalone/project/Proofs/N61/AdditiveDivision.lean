-- Origin: logic-lineages, module Proofs.N61.AdditiveDivision; 7 of 210 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import OriginalProblems.Patterns

/-! # AdditiveDivision

1 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`limit_of_cofinal_above`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem limit_of_cofinal_above {a : Ord} (h0 : 0 < a)
    (h : ∀ x < a, ∃ y < a, x < y) : Order.IsSuccLimit a := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit a with hA|⟨p,rfl⟩|hA
  · exact False.elim (h0.ne' hA)
  · obtain ⟨y,hy,hyp⟩ := h p (Order.lt_succ p)
    exact False.elim (hyp.not_ge (Order.lt_succ_iff.mp hy))
  · exact hA

end Proofs.N61
