import LogicUnity.CrossRepo.RnCompositionalComparison

/-!
# Interacting unit codes with a full first-row prefix

The active carrier consists of `k` three-point units. Row one relates every
ordered pair in that entire prefix, including pairs in different units.
Row two retains the adjacent source-target pair in each unit. The final
`n` points are free tails. Codes use the original finite bit-matrix format;
values are the original unmarked maximum.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockCode

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCodedMinima
open Proofs.N61

/-- The entire unit prefix is a first-row chain. -/
def first (k i j : ℕ) : Prop := i ≤ j ∧ (i = j ∨ j < 3 * k)

instance (k i j : ℕ) : Decidable (first k i j) :=
  inferInstanceAs (Decidable (i ≤ j ∧ (i = j ∨ j < 3 * k)))

/-- Saturate row one on the active prefix while retaining all row-two units. -/
def chainCode (k n : ℕ) : ℕ :=
  encodeMatrix 2 (3 * k + n) (fun r i j =>
    if r = 1 then decide (first k i j)
    else decide (RnCompositionalCode.second k i j))

theorem chainCode_size (k n : ℕ) : size (chainCode k n) = 3 * k + n :=
  size_encodeMatrix _ _ _

theorem chainCode_first {k n i j : ℕ} (hi : i < 3 * k + n) (hj : j < 3 * k + n) :
    rel (chainCode k n) 1 i j ↔ first k i j := by
  rw [chainCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem chainCode_second {k n i j : ℕ} (hi : i < 3 * k + n) (hj : j < 3 * k + n) :
    rel (chainCode k n) 2 i j ↔ RnCompositionalCode.second k i j := by
  rw [chainCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

/-- Adjacent row-two pairs remain convex under the stronger first row. -/
theorem chainCode_pattern {k n : ℕ} (hpos : 0 < 3 * k + n) :
    pattern 2 (chainCode k n) := by
  refine ⟨by rw [chainCode_size]; exact hpos, ?_⟩
  intro r hr x hx y hy z hz
  rw [chainCode_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  have hz0 (a b : ℕ) : rel (chainCode k n) 0 a b ↔ a ≤ b := by simp [rel]
  rcases hr' with rfl | rfl
  · simp only [zero_add, chainCode_first hx hx, chainCode_first hx hy,
      chainCode_first hy hz, chainCode_first hx hz, hz0]
    unfold first
    omega
  · simp only [show 1 + 1 = 2 from rfl, chainCode_second hx hx,
      chainCode_second hx hy, chainCode_second hy hz, chainCode_second hx hz,
      chainCode_first hx hy, chainCode_first hy hz]
    unfold first RnCompositionalCode.second
    omega

theorem chainCode_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    ∃ f, covers rows 2 (chainCode k n) f :=
  code_coverable_of_pattern hR (chainCode_pattern hpos)

/-- The original unmarked value of the interacting code. -/
noncomputable def value (k n : ℕ) : Ord := canonicalValue 2 (chainCode k n)

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < 3 * k + n) :
    valueIs rows 2 (chainCode k n) (value k n) := by
  rw [value, ← codeValue_eq_canonical hR (chainCode_pattern hpos)]
  exact codeValue_valueIs hR (chainCode_pattern hpos)

/-- With one unit, saturation adds no new first-row requirement. -/
theorem chainCode_one (n : ℕ) : chainCode 1 n = RnCompositionalCode.serialCode 1 n := by
  unfold chainCode RnCompositionalCode.serialCode
  congr 2
  funext r i j
  by_cases hr : r = 1
  · simp only [hr, ↓reduceIte]
    congr 1
    apply propext
    unfold first RnCompositionalCode.first
    omega
  · simp only [hr, ↓reduceIte]

theorem value_one (n : ℕ) : value 1 n = RnCompositionalCode.value 1 n := by
  unfold value RnCompositionalCode.value
  rw [chainCode_one]

end LogicUnity.CrossRepo.RnCrossBlockCode
