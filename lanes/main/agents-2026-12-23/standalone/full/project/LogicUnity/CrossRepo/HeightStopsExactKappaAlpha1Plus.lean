-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus; 10 of 518 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.AnswerCoreChainFixed
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import LogicUnity.CrossRepo.HeightStopsTerminalCaps

/-! # HeightStopsExactKappaAlpha1Plus

1 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus:
`nextEps_lt_A`.
-/

namespace LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.DotAnswerCoreWall (O A admissible_epsilon)

open LogicUnity.CrossRepo.DotWilkenHeight (nativeChainIndex nativeChainIndex_lt_A iSup_nativeChainIndex terminal_data_for_native_chain)

open LogicUnity.CrossRepo.AnswerCoreChainFixed (nativeChainIndex_strictMono)

open LogicUnity.CrossRepo.HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)

open LogicUnity.CrossRepo.RnChainVeblenCube (chainValue)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.RnKappaRecursion (kappaVal kappaVal_spec kappaVal_lt_coreBound le_kappaVal lhVal lhVal_zero lhVal_add lhVal_strictMono iSup_lhVal_eq_kappaVal_limit)

open LogicUnity.CrossRepo.RnCarlsonRecurrence (isSuccLimit_omega0_opow exists_add_opow_last)

open LogicUnity.CrossRepo.RnCarlsonRow2Recurrence (muVal)

open LogicUnity.CrossRepo.RnAnswerCoreReduction (lhVal_opow_le)

open LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure (canonicalAnswer_two_mul_lt)

open LogicUnity.CrossRepo.HeightCoreThetaDichotomy (min1_iff_openWall stops_of_min1_of_isSuccLimit)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.RoadmapHeight (Stops)

section Helpers

/-- `A = canonicalAnswer 2` is closed under `nextEps`. -/
theorem nextEps_lt_A {R : Rows} (hR : presents (· ≤ 2) false R) {x : O} (hx : x < A) :
    nextEps x < A := by
  rw [← iSup_nativeChainIndex] at hx
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  have hlt : x < nativeChainIndex (n + 1) :=
    hn.trans (nativeChainIndex_strictMono (Nat.lt_succ_self n))
  have hep : (ω : O) ^ nativeChainIndex (n + 1) = nativeChainIndex (n + 1) :=
    (terminal_data_for_native_chain hR n).1
  exact (nextEps_le_of_lt_eps hlt hep).trans_lt (nativeChainIndex_lt_A (n + 1))

end Helpers

end LogicUnity.CrossRepo.HeightStopsExactKappaAlpha1Plus
