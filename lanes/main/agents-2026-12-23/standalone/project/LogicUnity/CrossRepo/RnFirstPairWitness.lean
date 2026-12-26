-- Origin: logic-unity, module LogicUnity.CrossRepo.RnFirstPairWitness; 3 of 468 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnFirstPairWitness

1 of the 25 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnFirstPairWitness:
`push`.
-/

namespace LogicUnity.CrossRepo.RnFirstPairWitness

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

/-- The de Bruijn environment extension used by `sigma`. -/
def push (k : ℕ) (x : Fin k → Ord) (v : ℕ → Ord) : ℕ → Ord :=
  fun i => if h : i < k then x ⟨i, h⟩ else v (i - k)

end LogicUnity.CrossRepo.RnFirstPairWitness
