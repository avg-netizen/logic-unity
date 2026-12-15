import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnCompositionalSource
import Proofs.N61.FiniteCodeExtensions

/-!
# Original codes for serial units and their finite free tails

There are `3*k+n` points. Each consecutive three-point block has the full
row-one chain and the single proper row-two edge from its second to its third
point. The final `n` points require only diagonal rows. No positive row edge
crosses a block boundary. The value is the original unmarked maximum.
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

/-- A concrete original-code cover exists for every serial unit forest in a
pure-R₂ presentation. No unbounded-pair supplier is assumed. -/
theorem serialCode_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    ∃ f, covers rows 2 (serialCode k n) f :=
  code_coverable_of_pattern hR (serialCode_pattern hpos)

/-- The original unmarked value, with no numerical first-pair calibration. -/
noncomputable def value (k n : ℕ) : Ord := canonicalValue 2 (serialCode k n)

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    valueIs rows 2 (serialCode k n) (value k n) := by
  rw [value, ← codeValue_eq_canonical hR (serialCode_pattern hpos)]
  exact codeValue_valueIs hR (serialCode_pattern hpos)

end LogicUnity.CrossRepo.RnCompositionalCode

#print axioms LogicUnity.CrossRepo.RnCompositionalCode.serialCode_pattern
#print axioms LogicUnity.CrossRepo.RnCompositionalCode.serialCode_coverable
#print axioms LogicUnity.CrossRepo.RnCompositionalCode.value_spec
