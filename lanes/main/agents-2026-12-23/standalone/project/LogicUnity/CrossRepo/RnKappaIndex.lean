-- Origin: logic-unity, module LogicUnity.CrossRepo.RnKappaIndex; 8 of 372 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnKappaIndex

2 of the 52 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnKappaIndex:
`Laws`, `Wall`.
-/

namespace LogicUnity.CrossRepo.RnKappaIndex

open OriginalProblems.Patterns Ordinal

/-- The four row-one laws the argument uses. -/
structure Laws (R : Ord → Ord → Prop) : Prop where
  refl : ∀ a, R a a
  le : ∀ {a b}, R a b → a ≤ b
  trans : ∀ {a b c}, R a b → R b c → R a c
  between : ∀ {a b c}, R a c → a ≤ b → b ≤ c → R a b

/-- Abstract hard wall: no point at or below `H` reaches beyond `H`. -/
def Wall (R : Ord → Ord → Prop) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ R u y

end LogicUnity.CrossRepo.RnKappaIndex
