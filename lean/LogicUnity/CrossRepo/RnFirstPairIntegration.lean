import LogicUnity.CrossRepo.RnFirstPairWitness
import LogicUnity.CrossRepo.RnEffectivePairTail
import LogicUnity.CrossRepo.RnCompositionalComparison
import LogicUnity.CrossRepo.RnCrossBlockCode
import LogicUnity.CrossRepo.RnCrossBlockJump
import LogicUnity.CrossRepo.RnLimitRowCode

/-!
# Numerical first-pair calibration in the completed correspondence fragments

A-R1032 supplies the first pair from the pure-R2 presentation alone.
The older symbolic value formulas therefore become numerical, without
changing their original-code or positive-cover convention.
-/

namespace LogicUnity.CrossRepo.RnFirstPairIntegration

open OriginalProblems.Patterns Ordinal R1Calculator
open Proofs.N61
open LogicUnity.CrossRepo.RnFirstPairWitness
open LogicUnity.CrossRepo.RnFirstPairMinima
open LogicUnity.CrossRepo.RnEffectivePairTail

theorem serial_one_value {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnCompositionalCode.value 1 n = ε₀ * (ω + 1) + (n : Ord) := by
  rw [RnCompositionalComparison.value_one_tail hR n,
    firstTarget_eq_epsilon_mul_omega_succ hR]

theorem interacting_one_value {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnCrossBlockCode.value 1 n = ε₀ * (ω + 1) + (n : Ord) := by
  rw [RnCrossBlockCode.value_one, serial_one_value hR]

theorem limit_sibling_zero_value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    RnLimitRowCode.value 0 = ε₀ * (ω + 1) := by
  rw [RnLimitRowCode.value_zero_eq_firstTarget hR,
    firstTarget_eq_epsilon_mul_omega_succ hR]

theorem pairTail_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c s : ℕ} (hc : pattern 2 c) (hs : PairTailShape c s) :
    canonicalValue 2 c = ε₀ * (ω + 1) + ((size c - (s + 2) : ℕ) : Ord) := by
  rw [pairTail_canonical hR hc hs, firstTarget_eq_epsilon_mul_omega_succ hR]

theorem pairTail_valueIs {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c s : ℕ} (hc : pattern 2 c) (hs : PairTailShape c s) :
    valueIs rows 2 c (ε₀ * (ω + 1) + ((size c - (s + 2) : ℕ) : Ord)) := by
  rw [← firstTarget_eq_epsilon_mul_omega_succ hR]
  exact pairTail_valueIs_pure hR hc hs

theorem interacting_value_above_first_target {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ε₀ * (ω + 1) < RnCrossBlockCode.value k n := by
  have h := RnCrossBlockJump.old_value_lt_value hR hk n 1 0 (by decide)
  simpa only [serial_one_value hR 0, Nat.cast_zero, add_zero] using h

theorem limit_sibling_value_above_first_target {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) :
    ε₀ * (ω + 1) < RnLimitRowCode.value k := by
  have h := RnLimitRowCode.value_strictMono hR hk
  rwa [limit_sibling_zero_value hR] at h

end LogicUnity.CrossRepo.RnFirstPairIntegration

#print axioms LogicUnity.CrossRepo.RnFirstPairIntegration.serial_one_value
#print axioms LogicUnity.CrossRepo.RnFirstPairIntegration.pairTail_value
#print axioms LogicUnity.CrossRepo.RnFirstPairIntegration.limit_sibling_zero_value
