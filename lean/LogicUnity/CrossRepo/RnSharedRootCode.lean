import LogicUnity.CrossRepo.RnRootedMinima
import LogicUnity.CrossRepo.RnCompositionalMinima
import LogicUnity.CrossRepo.RnFirstPairIntegration
import Proofs.N61.FiniteCodeExtensions

/-!
# Original codes with one common root over serial unit blocks

Only the new common root reaches across unit boundaries. The old unit
sources do not acquire the stronger full-chain crossing requirements.
The final n points are free diagonal tails outside the rooted prefix.
-/

namespace LogicUnity.CrossRepo.RnSharedRootCode

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCodedMinima
open Proofs.N61

def first (k i j : ℕ) : Prop :=
  i ≤ j ∧ (i = j ∨ j ≤ 3*k ∧ (i = 0 ∨ (i-1)/3 = (j-1)/3))

def second (k i j : ℕ) : Prop :=
  i = j ∨ i % 3 = 2 ∧ j = i+1 ∧ j ≤ 3*k

instance (k i j : ℕ) : Decidable (first k i j) := inferInstanceAs
  (Decidable (i ≤ j ∧ (i = j ∨ j ≤ 3*k ∧ (i = 0 ∨ (i-1)/3 = (j-1)/3))))

instance (k i j : ℕ) : Decidable (second k i j) := inferInstanceAs
  (Decidable (i = j ∨ i % 3 = 2 ∧ j = i+1 ∧ j ≤ 3*k))

def sharedCode (k n : ℕ) : ℕ :=
  encodeMatrix 2 (3*k+1+n) (fun r i j =>
    if r = 1 then decide (first k i j) else decide (second k i j))

theorem sharedCode_size (k n : ℕ) : size (sharedCode k n) = 3*k+1+n :=
  size_encodeMatrix _ _ _

theorem sharedCode_first {k n i j : ℕ}
    (hi : i < 3*k+1+n) (hj : j < 3*k+1+n) :
    rel (sharedCode k n) 1 i j ↔ first k i j := by
  rw [sharedCode,rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem sharedCode_second {k n i j : ℕ}
    (hi : i < 3*k+1+n) (hj : j < 3*k+1+n) :
    rel (sharedCode k n) 2 i j ↔ second k i j := by
  rw [sharedCode,rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem sharedCode_pattern (k n : ℕ) : pattern 2 (sharedCode k n) := by
  refine ⟨by rw [sharedCode_size]; omega,?_⟩
  intro r hr x hx y hy z hz
  rw [sharedCode_size] at hx hy hz
  have hr' : r=0 ∨ r=1 := by omega
  have hz0 (a b : ℕ) : rel (sharedCode k n) 0 a b ↔ a ≤ b := by simp [rel]
  rcases hr' with rfl | rfl
  · simp only [zero_add,sharedCode_first hx hx,sharedCode_first hx hy,
      sharedCode_first hy hz,sharedCode_first hx hz,hz0]
    unfold first
    omega
  · simp only [show 1+1=2 from rfl,sharedCode_second hx hx,sharedCode_second hx hy,
      sharedCode_second hy hz,sharedCode_second hx hz,
      sharedCode_first hx hy,sharedCode_first hy hz]
    unfold first second
    omega

theorem sharedCode_coverable {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k n : ℕ) : ∃ f, covers rows 2 (sharedCode k n) f :=
  code_coverable_of_pattern hR (sharedCode_pattern k n)

noncomputable def value (k n : ℕ) : Ord := canonicalValue 2 (sharedCode k n)

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    valueIs rows 2 (sharedCode k n) (value k n) := by
  rw [value,← codeValue_eq_canonical hR (sharedCode_pattern k n)]
  exact codeValue_valueIs hR (sharedCode_pattern k n)

end LogicUnity.CrossRepo.RnSharedRootCode
