-- Origin: logic-lineages, module Proofs.N61.TwoBlockReflection; 7 of 179 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.ZeroLanguage

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Finite signed extension spectra for the second resemblance row

A first-block tuple is checked against the entire *set* of possible
second-block signed diagrams. Only finite disjunction is needed at a
fixed arity. The one-block contract supplies the other direction.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

theorem sigma_two {R : Rows} {A : ℕ → Prop} {b : Bool} {a : Ord} {p : Matrix} {m l : ℕ} {v : ℕ → Ord} :
    sigma R A b a p [m,l] v ↔
      ∃ w : Fin m → Ord, (∀ j, w j<a) ∧
        ∀ u : Fin l → Ord, (∀ i, u i<a) → p.eval R A b (push l u (push m w v)) := by
  change (∃ w : Fin m → Ord, (∀ j, w j<a) ∧
    ¬ ∃ u : Fin l → Ord, (∀ i, u i<a) ∧ ¬ p.eval R A b (push l u (push m w v))) ↔ _
  simp only [not_exists,not_and,not_not]

end Proofs.N61
