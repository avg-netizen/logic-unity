-- Origin: logic-unity, module LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega; 2 of 1690 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Alexander313.Carlson.Core
import OriginalProblems.Patterns

/-! # RnBeyondCoreOmegaPowOmega

1 of the 62 declarations of the library file are kept.
-/

namespace LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega

open Classical Ordinal OriginalProblems.Patterns

open Alexander313.Carlson (coreBound)

open scoped Ordinal

variable {rows : Rows}

/-- The `n`-th beyond-core limit level `L n = coreBound * ω ^ n`. -/
noncomputable def L (n : ℕ) : Ord := coreBound * ω ^ (n : Ord)

end LogicUnity.CrossRepo.RnBeyondCoreOmegaPowOmega
