-- Origin: logic-lineages, module Proofs.N61.DiagramRecursion; 8 of 208 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.ZeroLanguage

/-! (Text of the whole file in the library; not everything it names is kept here.)

# A signed-diagram recursion for the original additive R₂ and pure R₃

Starting from the exact finite atomic signatures, the successor operator
uses only equality of signatures, containment of finite extension
spectra, and equality of the third-row blocking profiles. Comparisons
look only at previously available right endpoints. This independently
defined recursion is checked against the frozen prenex presentations.

Quantification over finite tuples of ordinals remains; this is not an
effective arithmetic normal form or a claim about the core order type.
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
