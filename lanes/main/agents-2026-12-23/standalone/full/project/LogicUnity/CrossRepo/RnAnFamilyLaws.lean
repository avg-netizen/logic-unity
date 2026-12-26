-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAnFamilyLaws; 4 of 291 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnTopPoint
import Proofs.N61.IV6Levels

/-! # RnAnFamilyLaws

1 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnAnFamily:
`rows1_between`.
-/

namespace LogicUnity.CrossRepo.RnAnFamily

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e

local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

section Iso

variable {X : Ord}

/-- Rows one is right-convex. -/
theorem rows1_between (hR : presents (· ≤ 2) false rows) {a b c : Ord} (hab : a ≤ b)
    (hbc : b ≤ c) (h : rows 1 a c) : rows 1 a b :=
  Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) hab hbc h

end Iso

end LogicUnity.CrossRepo.RnAnFamily
