-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Log; 4 of 361 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1110, which presents the file).
import LogicUnity.CrossRepo.Wilken2021FineLoc

/-! # Wilken2021Log

1 of the 26 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`logend`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- `logend(η)`: the exponent of the last summand of the Cantor normal form (`0` for `η = 0`). -/
noncomputable def logend (η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if η = 0 then 0 else log ω (lastSplit η).2

end LogicUnity.CrossRepo.Wilken2021
