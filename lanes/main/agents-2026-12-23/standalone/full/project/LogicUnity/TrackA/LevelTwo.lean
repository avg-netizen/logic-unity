-- Origin: logic-unity, module LogicUnity.TrackA.LevelTwo; 7 of 403 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.TrackA.PairLimit

/-! # LevelTwo

2 of the 44 declarations of the library file are kept.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- One pair limit over a limit forest of value `l`, the repeated limit row having item
value `a`. -/
noncomputable def pairStepA (a l : Ordinal.{0}) : Ordinal.{0} := ⨆ j, gseq l a j

/-- The action of "limit row with items of value `a`, generator row, forest of value `τ`
below" on a limit forest of value `l`. -/
noncomputable def H (l a τ : Ordinal.{0}) : Ordinal.{0} :=
  if τ = 0 then l + ω ^ J l a else Hier (pairStepA a) (τ - 1) l

end LogicUnity.TrackA
