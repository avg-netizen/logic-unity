-- Origin: logic-unity, module LogicUnity.TrackA.MarkerHier; 3 of 478 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.TrackA.PairLimit

/-! # MarkerHier

1 of the 36 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`Delta`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- One transfer marker over the operator `g`. -/
noncomputable def Delta (g : Ordinal.{0} → Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  fun t => Hier g (ω ^ t) t

end LogicUnity.TrackA
