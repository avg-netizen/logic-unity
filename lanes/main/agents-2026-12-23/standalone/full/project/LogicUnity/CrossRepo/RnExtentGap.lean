-- Origin: logic-unity, module LogicUnity.CrossRepo.RnExtentGap; 3 of 196 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RnExtentGap

1 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnExtentGap:
`second_refl_of_presents`.
-/

namespace LogicUnity.CrossRepo.RnExtentGap

open Ordinal OriginalProblems.Patterns

theorem second_refl_of_presents {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h2 : allowed 2) (a : Ord) : rows 2 a a :=
  (hR.2 2 (by decide) h2 a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

end LogicUnity.CrossRepo.RnExtentGap
