-- Origin: logic-unity, module LogicUnity.CrossRepo.LineagesAnchor; 2 of 114 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import LogicUnity.CrossRepo.RnWilken313

/-! # LineagesAnchor

2 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Lineages:
`Q`, `hQ`.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27

open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}

abbrev Q := RnWilken313.rows

theorem hQ : presents (· ≤ 2) false Q := RnWilken313.presents_rows

end

end LogicUnity.CrossRepo.Lineages
