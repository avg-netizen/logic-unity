-- Origin: logic-lineages, module Proofs.N61.IV6Levels; 16 of 126 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.FixedPoint
import OriginalProblems.Patterns

/-! # IV6Levels

2 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`one_block_up`, `rowOne_between`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem one_block_up {R : Rows} {A : ℕ → Prop} {additive : Bool} {a b : Ord} (hab : a ≤ b)
    (p : Matrix) (ks : List ℕ) (hks : ks.length ≤ 1) (v : ℕ → Ord) :
    sigma R A additive a p ks v → sigma R A additive b p ks v := by
  rcases ks with (_ | ⟨k,(_ | ⟨l,ls⟩)⟩)
  · exact id
  · rintro ⟨w,hw,h⟩
    exact ⟨w,fun i => (hw i).trans_le hab,h⟩
  · simp at hks

/-- Exact right convexity of the source row one (no analogous claim for higher rows). -/
theorem rowOne_between {R : Rows} {A : ℕ → Prop} {additive : Bool}
    (hR : presents A additive R) (hA : A 1) {a b c : Ord}
    (hab : a ≤ b) (hbc : b ≤ c) (h : R 1 a c) : R 1 a b := by
  have ht := ((hR.2 1 Nat.one_pos hA a c).mp h).2
  refine (hR.2 1 Nat.one_pos hA a b).mpr ⟨hab,fun ks hks n p hp v hv => ?_⟩
  exact ⟨one_block_up hab p ks hks v,fun h => (ht ks hks n p hp v hv).mpr
    (one_block_up hbc p ks hks v h)⟩

end Proofs.N61
