-- Origin: logic-lineages, module Proofs.N61.ThreeBlockReflection; 11 of 126 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.ZeroLanguage

/-! # ThreeBlockReflection

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`sigma_three`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

theorem sigma_three {R : Rows} {A : ℕ → Prop} {b : Bool} {a : Ord} {p : Matrix} {m l r : ℕ} {v : ℕ → Ord} :
    sigma R A b a p [m,l,r] v ↔
      ∃ w : Fin m → Ord, (∀ i, w i<a) ∧
        ∀ u : Fin l → Ord, (∀ i, u i<a) →
          ∃ t : Fin r → Ord, (∀ i, t i<a) ∧ ¬ p.eval R A b (push r t (push l u (push m w v))) := by
  change (∃ w : Fin m → Ord, (∀ j, w j<a) ∧
    ¬ ∃ u : Fin l → Ord, (∀ i, u i<a) ∧
      ¬ ∃ t : Fin r → Ord, (∀ i, t i<a) ∧ ¬ p.eval R A b (push r t (push l u (push m w v)))) ↔ _
  simp only [not_exists,not_and,not_not]
  push_neg
  rfl

end Proofs.N61
