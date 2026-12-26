-- Origin: logic-lineages, module Proofs.N61.DiagramRecursion; 8 of 208 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.ZeroLanguage

/-! # DiagramRecursion

1 of the 19 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`push_below`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

theorem push_below {a : Ord} {n m : ℕ} {v : ℕ → Ord} {w : Fin m → Ord}
    (hv : ∀ i < n, v i < a) (hw : ∀ j, w j < a) :
    ∀ i < m+n, push m w v i < a := by
  intro i hi
  unfold push
  split
  · exact hw _
  · exact hv _ (by omega)

end Proofs.N61
