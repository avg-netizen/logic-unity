-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenUpperExact; 4 of 66 lines, cut by cut.py.
-- Author: Codex (note A-R1805, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenCompareCut
import LogicUnity.CrossRepo.ConeWilkenUpperBound
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-! # ConeWilkenUpperExact

3 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenUpper:
`W_eq_O`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper

open Ordinal Wilken2021

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}

variable (L : Ladder Ω)

include L

open ConeDownJointStack (nestN bracket estimate)

open ConeDownOpusObstruction (L H)

open ConeBuchholzNCardinal (capN)

open LogicUnity.Lanes.AstraA LogicUnity.TrackA.Raw

theorem tower_eq (base : Ω 0 = 1) : oneInf Ω = DotBuchholzReference.O :=
  le_antisymm (ConeWilkenCompare.oneInf_le_O L base) (cut_le_oneInf L)

omit L in
theorem W_eq_O : oneInf stdΩ = DotBuchholzReference.O := tower_eq stdLadder stdΩ_zero

end LogicUnity.CrossRepo.ConeWilkenUpper
