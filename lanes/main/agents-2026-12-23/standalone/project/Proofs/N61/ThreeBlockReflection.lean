-- Origin: logic-lineages, module Proofs.N61.ThreeBlockReflection; 11 of 126 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import Proofs.N61.ZeroLanguage

/-! (Text of the whole file in the library; not everything it names is kept here.)

# The exact third row as a finite obstruction profile

For each first/second-block tuple, record all final-block signed atom
types. A set of types blocks a first-block choice if it contains the
whole final spectrum of some second-block tuple. The third-row test
compares the sets that block *every* first-block choice. These profiles
are finite at each arity; no effectiveness of the ordinal realizations
is assumed.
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
