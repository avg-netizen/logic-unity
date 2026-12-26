-- Origin: logic-unity, module LogicUnity.CrossRepo.RnWilkenLandmarksSibling; 18 of 176 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnLimitRowCode

/-! # RnWilkenLandmarksSibling

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnWilkenLandmarksSibling:
`value_pair`.
-/

namespace LogicUnity.CrossRepo.RnWilkenLandmarksSibling

open OriginalProblems.Patterns Ordinal Order

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnExtentGap

open LogicUnity.CrossRepo.RnUnitWrapping

open LogicUnity.CrossRepo.RnWrappingMinima

open LogicUnity.CrossRepo.RnLimitRowCode

open Proofs.N61

local notation "B" => RnLimitRowCode.value

variable {rows : Rows}

/-- `B(n)` is attained by such a pair. -/
theorem value_pair (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∃ r c b : Ord, r < c ∧ c < b ∧ rows 1 r (b + (n : Ord)) ∧ rows 1 c (b + (n : Ord)) ∧
      rows 2 c b ∧ B n = b + (n : Ord) := by
  have hf : Cov rows (diagram n) (minimumMap rows (diagram n)) := (diagram_isLeast hR n).1
  have htop := minimum_top_eq hR n
  let i0 : Fin (diagram n).n := ⟨0, by change 0 < 3 + n; omega⟩
  refine ⟨minimumMap rows (diagram n) i0, minimumMap rows (diagram n) (unitSource n),
    minimumMap rows (diagram n) (pivot n), hf.1 (by change 0 < 1; decide),
    hf.1 (by change 1 < 2; decide), ?_, ?_, ?_, value_eq_pivot_add hR n⟩
  · rw [← htop]
    exact hf.2 1 (Or.inl rfl) i0 (top n)
      (show first 0 (2 + n) from ⟨by omega, Or.inr (by omega)⟩)
  · rw [← htop]
    exact hf.2 1 (Or.inl rfl) (unitSource n) (top n)
      (show first 1 (2 + n) from ⟨by omega, Or.inr le_rfl⟩)
  · exact hf.2 2 (Or.inr rfl) (unitSource n) (pivot n)
      (show second 1 2 from Or.inr ⟨rfl, rfl⟩)

end LogicUnity.CrossRepo.RnWilkenLandmarksSibling
