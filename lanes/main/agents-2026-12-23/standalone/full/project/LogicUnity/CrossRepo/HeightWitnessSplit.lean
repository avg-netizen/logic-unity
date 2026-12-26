-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWitnessSplit; 15 of 450 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RoadmapHeight

/-! # HeightWitnessSplit

5 of the 43 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWitnessSplit:
`O`, `min1_succ_of_hardWall`, `stops_of_cofinal_openWall`.
-/

namespace LogicUnity.CrossRepo.HeightWitnessSplit

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RoadmapHeight (Rich Stops rich_iff stops_upper)

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows2_rows1)

open LogicUnity.CrossRepo.RnTopPointUnconditional (OpenWall)

open scoped Ordinal

abbrev O := Ordinal.{0}

section SplitCriteria

variable {R : Rows} (hR : presents (· ≤ 2) false R) {L : O}

theorem min1_of_openWall {X : O} (hX : OpenWall R X) : Min1 (R 1) X :=
  fun u hu => hX u hu X le_rfl

theorem min1_succ_of_hardWall {H : O} (hH : HardWall R H) : Min1 (R 1) (H + 1) :=
  fun u hu => hH u (Order.lt_add_one_iff.1 hu) (H + 1) (lt_add_one H)

theorem stops_of_cofinal_min1
    (h : ∀ x < L, ∃ κ, x < κ ∧ κ < L ∧ Min1 (R 1) κ) : Stops R L := by
  intro x hx
  obtain ⟨κ, hxκ, hκL, hmin⟩ := h x hx
  exact ⟨κ, hxκ, hκL, hmin x hxκ⟩

theorem stops_of_cofinal_openWall
    (h : ∀ x < L, ∃ X, x < X ∧ X < L ∧ OpenWall R X) : Stops R L :=
  stops_of_cofinal_min1 fun x hx =>
    let ⟨X, hxX, hXL, hO⟩ := h x hx
    ⟨X, hxX, hXL, min1_of_openWall hO⟩

end SplitCriteria

end LogicUnity.CrossRepo.HeightWitnessSplit
