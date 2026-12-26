-- Origin: logic-lineages, module Proofs.N27.Schematic; 16 of 181 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N27.Presents

/-! # Schematic

1 of the 24 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N27:
`ii3_iff`.
-/

namespace Proofs.N27

open OriginalProblems.Patterns

/-! ## II-3: the row existential is forced -/

/-- `ii3` with the row system eliminated: `presents (fun _ => True) false` has exactly one
solution, so only the value function, its comparison test and the order type remain. -/
theorem ii3_iff (n : ℕ) (h : n = 2 ∨ n = 3) (answer : Ord) :
    ii3 n h answer ↔ ∃ value : ℕ → Ord,
      (∀ c, pattern n c → valueIs (canon (fun _ => True) false) n c (value c)) ∧
      (∃ test : ℕ × ℕ → Bool, Computable test ∧ ∀ a b, pattern n a → pattern n b →
        (test (a,b) = true ↔ value a ≤ value b)) ∧
      Nonempty ((value '' {c | pattern n c}) ≃o Set.Iio answer) := by
  constructor
  · rintro ⟨rows, value, hp, hv, ht, ho⟩
    have hr : rows = canon (fun _ => True) false :=
      funext fun k => presents_unique_fun hp (presents_canon _ _) k (Or.inr trivial)
    subst hr
    exact ⟨value, hv, ht, ho⟩
  · rintro ⟨value, hv, ht, ho⟩
    exact ⟨_, value, presents_canon _ _, hv, ht, ho⟩

end Proofs.N27
