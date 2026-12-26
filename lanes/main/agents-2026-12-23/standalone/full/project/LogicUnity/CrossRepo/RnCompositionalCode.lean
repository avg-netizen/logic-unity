-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCompositionalCode; 48 of 90 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnCodedMinima
import Proofs.N61.FiniteCodeExtensions

/-! # RnCompositionalCode

11 of the 12 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCompositionalCode:
`first`, `second`, `serialCode`, `serialCode_size`, `serialCode_first`, `serialCode_second`,
`serialCode_pattern`, `value`, `value_spec`.
-/

namespace LogicUnity.CrossRepo.RnCompositionalCode

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCodedMinima

open Proofs.N61

/-- Row one is a chain inside each three-point unit block. -/
def first (k i j : ℕ) : Prop :=
  i ≤ j ∧ (i = j ∨ i / 3 = j / 3 ∧ j < 3 * k)

/-- Row two has one proper edge in each unit block. -/
def second (k i j : ℕ) : Prop :=
  i = j ∨ i / 3 = j / 3 ∧ i % 3 = 1 ∧ j % 3 = 2 ∧ j < 3 * k

instance (k i j : ℕ) : Decidable (first k i j) := inferInstanceAs
  (Decidable (i ≤ j ∧ (i = j ∨ i / 3 = j / 3 ∧ j < 3 * k)))

instance (k i j : ℕ) : Decidable (second k i j) := inferInstanceAs
  (Decidable (i = j ∨ i / 3 = j / 3 ∧ i % 3 = 1 ∧ j % 3 = 2 ∧ j < 3 * k))

/-- An executable code in the original bit-matrix format. -/
def serialCode (k n : ℕ) : ℕ :=
  encodeMatrix 2 (3 * k + n) (fun r i j =>
    if r = 1 then decide (first k i j) else decide (second k i j))

theorem serialCode_size (k n : ℕ) : size (serialCode k n) = 3 * k + n :=
  size_encodeMatrix _ _ _

theorem serialCode_first {k n i j : ℕ} (hi : i < 3 * k + n) (hj : j < 3 * k + n) :
    rel (serialCode k n) 1 i j ↔ first k i j := by
  rw [serialCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem serialCode_second {k n i j : ℕ} (hi : i < 3 * k + n) (hj : j < 3 * k + n) :
    rel (serialCode k n) 2 i j ↔ second k i j := by
  rw [serialCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- Every nonempty serial code satisfies the original pattern axioms. -/
theorem serialCode_pattern {k n : ℕ} (hpos : 0 < 3 * k + n) : pattern 2 (serialCode k n) := by
  refine ⟨by rw [serialCode_size]; exact hpos, ?_⟩
  intro r hr x hx y hy z hz
  rw [serialCode_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  have hz0 (a b : ℕ) : rel (serialCode k n) 0 a b ↔ a ≤ b := by simp [rel]
  rcases hr' with rfl | rfl
  · simp only [zero_add, serialCode_first hx hx, serialCode_first hx hy,
      serialCode_first hy hz, serialCode_first hx hz, hz0]
    unfold first
    omega
  · simp only [show 1 + 1 = 2 from rfl, serialCode_second hx hx,
      serialCode_second hx hy, serialCode_second hy hz, serialCode_second hx hz,
      serialCode_first hx hy, serialCode_first hy hz]
    unfold first second
    omega

/-- The original unmarked value, with no numerical first-pair calibration. -/
noncomputable def value (k n : ℕ) : Ord := canonicalValue 2 (serialCode k n)

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    valueIs rows 2 (serialCode k n) (value k n) := by
  rw [value, ← codeValue_eq_canonical hR (serialCode_pattern hpos)]
  exact codeValue_valueIs hR (serialCode_pattern hpos)

end LogicUnity.CrossRepo.RnCompositionalCode
