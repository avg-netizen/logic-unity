-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightStopsKappaOrbits; 9 of 1146 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.DotAnswerCoreWallChart

/-! # HeightStopsKappaOrbits

1 of the 48 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightStopsKappaOrbits:
`answer_isSuccLimit`.
-/

namespace LogicUnity.CrossRepo.HeightStopsKappaOrbits

open Classical Ordinal OriginalProblems.Patterns

open Order (IsSuccLimit)

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)

open LogicUnity.CrossRepo.RnBeyondCore (coreBound_min1_of)

open LogicUnity.CrossRepo.RnCarlsonRecurrence (canonicalAnswer_two_epsilon isSuccLimit_omega0_opow)

open LogicUnity.CrossRepo.RnKappaIndex (Min1 laws root root_le_of)

open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal lhVal kappaVal_spec kappaVal_strictMono lhVal_strictMono le_kappaVal kappaVal_le_lhVal kappaVal_lt_coreBound lhVal_lt_coreBound kappaVal_limit lhVal_lt_kappaVal_of_lt lhVal_valueIndex)

open LogicUnity.CrossRepo.RnSerialCalibration (rows2_rows1)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

section NextEpsAndClub

/-- `A = canonicalAnswer 2` is a limit ordinal. -/
theorem answer_isSuccLimit : IsSuccLimit A := by
  have hpos : (0 : O) < A := by
    change (0 : O) < Proofs.N61.canonicalAnswer 2
    rw [← canonicalAnswer_two_epsilon]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  change IsSuccLimit (Proofs.N61.canonicalAnswer 2)
  have h := isSuccLimit_omega0_opow hpos
  rwa [canonicalAnswer_two_epsilon] at h

end NextEpsAndClub

end LogicUnity.CrossRepo.HeightStopsKappaOrbits
