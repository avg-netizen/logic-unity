-- Origin: logic-unity, module LogicUnity.TrackA.PairLimit; 11 of 312 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.TrackA.IterJ

/-! # PairLimit

2 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`gseq`, `Hier`.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- The fundamental sequence of a pair limit, on values. -/
noncomputable def gseq (l₀ a : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => l₀
  | j + 1 => gseq l₀ a j + ω ^ J (gseq l₀ a j) a

/-- The iteration hierarchy over a step function `g`: `Hier g 0 = g`, successor = supremum
of the finite iterates, limit = supremum.  `J` is `Hier (fun a => a + ω ^ a)`. -/
noncomputable def Hier (g : Ordinal.{0} → Ordinal.{0}) (c : Ordinal.{0}) :
    Ordinal.{0} → Ordinal.{0} :=
  Ordinal.limitRecOn c g
    (fun _ F a => ⨆ n : ℕ, F^[n] a)
    (fun l _ IH a => ⨆ μ : Set.Iio l, IH μ.1 μ.2 a)

end LogicUnity.TrackA
