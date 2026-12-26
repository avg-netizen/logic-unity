-- Origin: logic-unity, module LogicUnity.CrossRepo.RnRow1Exactness; 7 of 439 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnRow1Exactness

3 of the 23 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnRow1Exactness:
`ext`, `ext_val`, `rel_zero_iff`.
-/

namespace LogicUnity.CrossRepo.RnRow1Exactness

open OriginalProblems.Patterns Ordinal

/-- Extend a finite labelling by zero. -/
noncomputable def ext {m : ℕ} (μ : Fin m → Ord) (t : ℕ) : Ord :=
  if h : t < m then μ ⟨t, h⟩ else 0

theorem ext_val {m : ℕ} (μ : Fin m → Ord) (x : Fin m) : ext μ x.val = μ x := by
  simp [ext, x.isLt]

theorem rel_zero_iff (c x y : ℕ) : rel c 0 x y ↔ x ≤ y := by
  simp [rel]

end LogicUnity.CrossRepo.RnRow1Exactness
