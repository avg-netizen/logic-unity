-- Origin: logic-unity, module LogicUnity.TrackA.RawTransfer; 3 of 697 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! # RawTransfer

1 of the 40 declarations of the library file are kept.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal

/-- The map of a copy with redirection: entries below `u` are fixed, `u` goes to `tgt`,
the others are shifted by `d`. -/
def sub (u tgt d v : ℕ) : ℕ := if v < u then v else if v = u then tgt else v + d

end LogicUnity.TrackA.Raw
