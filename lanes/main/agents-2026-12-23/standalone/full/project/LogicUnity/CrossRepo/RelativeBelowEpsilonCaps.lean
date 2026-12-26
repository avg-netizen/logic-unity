-- Origin: logic-unity, module LogicUnity.CrossRepo.RelativeBelowEpsilonCaps; 2 of 146 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.RelativeBelowEpsilon

/-! # RelativeBelowEpsilonCaps

1 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RelativeBelowEpsilonCaps:
`addIndec_of_eps`.
-/

namespace LogicUnity.CrossRepo.RelativeBelowEpsilonCaps

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 admissible_epsilon)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (Min1 IsLh)

open RnCarlson2016Part1Sec2 (AddIndec)

open LogicUnity.CrossRepo.DotWilkenHeight (relRoot relRoot_reaches relRoot_minimal relativeIndex)

open LogicUnity.CrossRepo.RelativeKappaWallRecurrence

open LogicUnity.CrossRepo.RelativeBelowEpsilon

theorem addIndec_of_eps {α : O} (ep : (ω : O) ^ α = α) : AddIndec α :=
  ⟨zero_lt_one.trans (admissible_epsilon ep).1, fun _ _ ha hb => eps_add_lt ep ha hb⟩

end LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
