-- Origin: logic-unity, module LogicUnity.CrossRepo.RnII3Canonical313; 46 of 84 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnSignedCore313
import Proofs.N61.II3Reduction
import Proofs.N61.OrderTwoSourceBridge

/-! # RnII3Canonical313

7 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnII3Canonical313:
`value_eq_canonical`, `image_eq_canonicalRange`, `ii3_two_iff`, `ii3_two_iff_complete_image`.
-/

namespace LogicUnity.CrossRepo.RnII3Canonical313

open OriginalProblems.Patterns Proofs.N27 Proofs.N61

/-- Every valid original order-two code has the same unmarked least maximum in
the signed two-row presentation and the original all-row presentation. -/
theorem value_eq_canonical {c : ℕ} (hc : pattern 2 c) :
    RnCarlson313.value c = canonicalValue 2 c :=
  orderTwo_value_eq_any RnWilken313.presents_rows hc
    (RnCoreConverse313.wilken_comparison.1 c hc)

/-- Equality of the complete images of unmarked maxima, not only cofinality. -/
theorem image_eq_canonicalRange :
    RnCarlson313.value '' {c | pattern 2 c} = canonicalRange 2 :=
  Set.image_congr (fun _ hc => value_eq_canonical hc)

/-- Correctness of the existing executable comparator for original all-row
canonical values, on the full valid-code domain. -/
theorem test_canonical {c d : ℕ} (hc : pattern 2 c) (hd : pattern 2 d) :
    RnCarlson313.test (c, d) = true ↔ canonicalValue 2 c ≤ canonicalValue 2 d := by
  rw [← value_eq_canonical hc, ← value_eq_canonical hd]
  exact RnCarlson313.test_correct c d

/-- The effective part of original II-3 has no remaining supplier. -/
theorem effectiveMinimaCompare_two : effectiveMinimaCompare 2 :=
  ⟨RnCarlson313.test, RnCarlson313.test_computable,
    fun _ _ hc hd => test_canonical hc hd⟩

/-- The remaining answer-identification question is exactly an ordinal
equality; computable comparison is already discharged. -/
theorem ii3_two_iff (θ : Ordinal.{0}) :
    ii3 2 (Or.inl rfl) θ ↔ θ = canonicalAnswer 2 := by
  rw [ii3_exact_remaining]
  exact and_iff_left effectiveMinimaCompare_two

/-- The entire image, including every valid original pattern, is order
isomorphic to the initial segment determined by its canonical order type. -/
noncomputable def complete_image_iso :
    (RnCarlson313.value '' {c | pattern 2 c}) ≃o Set.Iio (canonicalAnswer 2) :=
  (OrderIso.setCongr _ _ image_eq_canonicalRange).trans (canonicalAnswer_iso 2)

/-- An independently specified answer still needs calibration of the complete
unmarked image. A pointed-core bound or a cofinal subset does not provide it. -/
theorem ii3_two_iff_complete_image (θ : Ordinal.{0}) :
    ii3 2 (Or.inl rfl) θ ↔
      Nonempty ((RnCarlson313.value '' {c | pattern 2 c}) ≃o Set.Iio θ) := by
  constructor
  · intro h
    have he : θ = canonicalAnswer 2 := (ii3_two_iff θ).mp h
    subst θ
    exact ⟨complete_image_iso⟩
  · intro h
    exact ii3_two_of_restricted RnWilken313.presents_rows
      RnCarlson313.value RnCoreConverse313.wilken_comparison.1
      RnCarlson313.test RnCarlson313.test_computable
      (fun c d _ _ => RnCarlson313.test_correct c d) h

end LogicUnity.CrossRepo.RnII3Canonical313
