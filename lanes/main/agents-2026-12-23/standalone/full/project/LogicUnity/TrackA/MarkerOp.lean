-- Origin: logic-unity, module LogicUnity.TrackA.MarkerOp; 4 of 152 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.TrackA.MarkerHier

/-! # MarkerOp

1 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`MH`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- The marker iterated `i` times over `g`. -/
noncomputable def MH (g : Ordinal.{0} → Ordinal.{0}) (i : Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn i g (fun _ F => Delta F) (fun l _ IH t => ⨆ μ : Set.Iio l, IH μ.1 μ.2 t)

end LogicUnity.TrackA
