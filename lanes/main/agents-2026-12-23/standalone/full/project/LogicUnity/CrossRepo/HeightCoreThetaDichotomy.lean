-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightCoreThetaDichotomy; 46 of 473 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RoadmapHeight
import LogicUnity.CrossRepo.Wilken2021EndExt
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-! # HeightCoreThetaDichotomy

8 of the 43 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightCoreThetaDichotomy:
`min1_iff_openWall`, `stops_iff_min1_of_isSuccLimit`, `thetaSup_lt_oneInf`, `coreBound_isSuccLimit`.
-/

namespace LogicUnity.CrossRepo.HeightCoreThetaDichotomy

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper)

open LogicUnity.CrossRepo.RnKappaIndex (Min1 rows1_closed)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le)

open LogicUnity.CrossRepo.RnAnFamily (rows1_between)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open LogicUnity.CrossRepo.Wilken2021

open scoped Ordinal

abbrev O := Ordinal.{0}

section LimitEquivalence

variable {R : Rows} (hR : presents (· ≤ 2) false R)

include hR

/-- Globally in pure `R₂`, `≤₁`-minimality and being an open wall coincide at every ordinal. -/
theorem min1_iff_openWall (L : O) : Min1 (R 1) L ↔ OpenWall R L := by
  constructor
  · intro hmin u hu y hy hr
    exact hmin u hu (rows1_between hR hu.le hy hr)
  · intro hopen u hu hr
    exact hopen u hu L le_rfl hr

/-- `Stops R L` implies `Min1 (R 1) L` at every ordinal `L`. -/
theorem min1_of_stops {L : O} (hS : Stops R L) : Min1 (R 1) L := by
  intro u hu hr
  obtain ⟨y, huy, hyL, hnr⟩ := hS u hu
  exact hnr (rows1_between hR huy.le hyL.le hr)

/-- At any limit ordinal `L`, `Min1 (R 1) L` implies `Stops R L` via right-limit closure of `R 1`. -/
theorem stops_of_min1_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) (hmin : Min1 (R 1) L) :
    Stops R L := by
  intro x hx
  by_contra hno
  push Not at hno
  have hreach : R 1 x L := by
    refine rows1_closed hR hx.le ?_
    intro α hα
    have hm : max α x < L := max_lt hα hx
    have hsucc : max α x + 1 < L := by
      simpa [Order.succ_eq_add_one] using hL.succ_lt hm
    refine ⟨max α x + 1, (le_max_left α x).trans_lt (lt_add_one _), hsucc,
      hno _ ((le_max_right α x).trans_lt (lt_add_one _)) hsucc⟩
  exact hmin x hx hreach

/-- **Exact limit-ordinal equivalence:** at every limit ordinal `L` in pure `R₂`,
`Stops R L ↔ Min1 (R 1) L`. -/
theorem stops_iff_min1_of_isSuccLimit {L : O} (hL : Order.IsSuccLimit L) :
    Stops R L ↔ Min1 (R 1) L :=
  ⟨min1_of_stops hR, stops_of_min1_of_isSuccLimit hR hL⟩

end LimitEquivalence

section UniformTowerDichotomy

/-- `n ↦ thetaSup stdΩ (n + 1) 0` is strictly increasing in the level `n`. -/
theorem thetaSup_strictMono_level : StrictMono fun n : ℕ => thetaSup stdΩ (n + 1) 0 :=
  strictMono_nat_of_lt_succ fun n => thetaSup_lt_succ stdLadder (Nat.succ_pos n)

/-- Every finite Wilken tower level lies strictly below `oneInf stdΩ`
(sharpening A-R1477's non-strict `thetaSup stdΩ 2 0 ≤ oneInf stdΩ`). -/
theorem thetaSup_lt_oneInf (n : ℕ) : thetaSup stdΩ (n + 1) 0 < oneInf stdΩ :=
  (thetaSup_strictMono_level (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 1) 0) (n + 1))

/-- `coreBound` is a limit ordinal. -/
theorem coreBound_isSuccLimit : Order.IsSuccLimit coreBound := by
  refine Ordinal.isSuccLimit_iff.2 ⟨RnBeyondCore.coreBound_pos.ne', ?_⟩
  intro a ha
  exact ha.2 (lt_add_one a) (RnUnmarkedCore313.add_one_lt_coreBound ha.lt)

end UniformTowerDichotomy

end LogicUnity.CrossRepo.HeightCoreThetaDichotomy
