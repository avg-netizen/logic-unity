-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure; 42 of 299 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnCarlsonRecurrence

/-! # RnCoreBoundEpsilonClosure

3 of the 30 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure:
`lhVal_mul_nat_eq`.
-/

namespace LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnII3Canonical313

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnUnmarkedCore313

open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws

open LogicUnity.CrossRepo.RnKappaRecursion

open LogicUnity.CrossRepo.RnCarlsonRecurrence

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- Since `ω ^ canonicalAnswer 2 = canonicalAnswer 2`, `canonicalAnswer 2` is closed under
ordinal multiplication. -/
theorem canonicalAnswer_two_mul_lt {α β : O}
    (hα : α < canonicalAnswer 2) (hβ : β < canonicalAnswer 2) :
    α * β < canonicalAnswer 2 := by
  have h1 : α < (ω : O) ^ canonicalAnswer 2 := canonicalAnswer_two_epsilon.symm ▸ hα
  have h2 : β < (ω : O) ^ canonicalAnswer 2 := canonicalAnswer_two_epsilon.symm ▸ hβ
  have hadd_lt : ∀ {a b : O}, a < canonicalAnswer 2 → b < canonicalAnswer 2 →
      a + b < canonicalAnswer 2 := by
    intro a b ha hb
    have hlt := (add_lt_add_iff_left a).2 hb
    rwa [canonicalAnswer_two_add_indecomp ha] at hlt
  have hlim : Order.IsSuccLimit (canonicalAnswer 2) := by
    refine ⟨not_isMin_iff.2 ⟨0, zero_lt_canonicalAnswer_two⟩, fun b hb => ?_⟩
    exact hb.2 (Order.lt_succ b) (hadd_lt hb.1 (by simpa using nat_lt_canonicalAnswer_two 1))
  have hα_lt : ∃ γ < canonicalAnswer 2, α < (ω : O) ^ γ := by
    by_contra hall
    push Not at hall
    have hle : (ω : O) ^ canonicalAnswer 2 ≤ α :=
      (Order.isNormal_iff.1 (Ordinal.isNormal_opow one_lt_omega0)).2 _ hlim α hall
    exact h1.not_ge hle
  have hβ_lt : ∃ δ < canonicalAnswer 2, β < (ω : O) ^ δ := by
    by_contra hall
    push Not at hall
    have hle : (ω : O) ^ canonicalAnswer 2 ≤ β :=
      (Order.isNormal_iff.1 (Ordinal.isNormal_opow one_lt_omega0)).2 _ hlim β hall
    exact h2.not_ge hle
  obtain ⟨γ, hγ, hαγ⟩ := hα_lt
  obtain ⟨δ, hδ, hβδ⟩ := hβ_lt
  calc α * β
      ≤ (ω : O) ^ γ * (ω : O) ^ δ := mul_le_mul' hαγ.le hβδ.le
    _ = (ω : O) ^ (γ + δ) := (opow_add (ω : O) γ δ).symm
    _ < canonicalAnswer 2 := opow_lt_canonicalAnswer_two (hadd_lt hγ hδ)

/-- `lhVal (α * n) = lhVal α * n` for every `α < canonicalAnswer 2` and `n : ℕ`. -/
theorem lhVal_mul_nat_eq {α : O} (hα : α < canonicalAnswer 2) :
    ∀ n : ℕ, lhVal (α * (n : O)) = lhVal α * (n : O)
  | 0 => by simp [lhVal_zero]
  | n + 1 => by
    have hαn : α * (n : O) < canonicalAnswer 2 :=
      canonicalAnswer_two_mul_lt hα (nat_lt_canonicalAnswer_two n)
    rw [Nat.cast_succ, mul_add_one, mul_add_one, lhVal_add hαn hα, lhVal_mul_nat_eq hα n]

end LogicUnity.CrossRepo.RnCoreBoundEpsilonClosure
