-- Origin: logic-unity, module LogicUnity.TrackA.IterJ; 5 of 133 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import Mathlib.Tactic

/-! # IterJ

1 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`J`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- The iteration hierarchy. -/
noncomputable def J (l : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn l (fun a => a + ω ^ a)
    (fun _ Jl a => ⨆ n : ℕ, Jl^[n] a)
    (fun l _ IH a => ⨆ μ : Set.Iio l, IH μ.1 μ.2 a)

end LogicUnity.TrackA
