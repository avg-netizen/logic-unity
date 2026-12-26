-- Origin: logic-unity, module LogicUnity.CrossRepo.O10Gain2Dialogue; 1 of 168 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! # O10Gain2Dialogue

1 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.O10Gain2:
`dy`.
-/

namespace LogicUnity.CrossRepo.O10Gain2

open Ordinal

def dy {α : Type} (f : α → α) (x : α) (n : ℕ) := f^[2^n] x

end LogicUnity.CrossRepo.O10Gain2
