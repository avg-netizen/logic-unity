-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSerialCalibrationShift; 9 of 862 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.RnFirstPairWitness

/-! # RnSerialCalibrationShift

4 of the 58 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSerialCalibration:
`Mx`, `HardWall`, `push_lt`, `push_ge`.
-/

namespace LogicUnity.CrossRepo.RnSerialCalibration

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

abbrev Mx := OriginalProblems.Patterns.Matrix

section Shift

variable {rows : Rows}

/-- No point at or below `H` reaches beyond `H` in row one. -/
def HardWall (rows : Rows) (H : Ord) : Prop := ∀ u ≤ H, ∀ y, H < y → ¬ rows 1 u y

end Shift

section Prefix

variable {rows : Rows}

open RnFirstPairWitness (push)

theorem push_lt {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : i < k) :
    push k x v i = x ⟨i, h⟩ := by
  simp [push, h]

theorem push_ge {k : ℕ} (x : Fin k → Ord) (v : ℕ → Ord) {i : ℕ} (h : k ≤ i) :
    push k x v i = v (i - k) := by
  simp [push, show ¬ i < k by omega]

end Prefix

end LogicUnity.CrossRepo.RnSerialCalibration
