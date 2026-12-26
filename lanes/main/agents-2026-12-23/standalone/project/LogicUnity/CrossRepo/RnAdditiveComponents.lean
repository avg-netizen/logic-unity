-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAdditiveComponents; 11 of 861 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Proofs.N61.AdditiveSuccessor
import Proofs.N61.StrictRows

/-! # RnAdditiveComponents

2 of the 82 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnAdditiveComponents:
`additive_rowOne_eq_of_zero_or_not_principal`.
-/

namespace LogicUnity.CrossRepo.RnAdditiveComponents

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open Order (IsSuccLimit)

open scoped Ordinal

private abbrev O := Ordinal.{0}

section AdditiveRowOneGeneral

variable {R : Rows} {A : ℕ → Prop}

/-- In any additive presentation admitting row 1, `0` and every non-additively-principal ordinal
have trivial `≤₁`-reach (`R 1 x y → y = x`) and `lh₁(x) = x`. -/
theorem additive_rowOne_eq_of_zero_or_not_principal (hR : presents A true R) (h1 : A 1)
    {x y : O} (hx : x = 0 ∨ ¬ IsPrincipal (· + ·) x) (hr : R 1 x y) : y = x := by
  have hle : x ≤ y := presented_row_le hR h1 hr
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hle (Ne.symm hne)
  rcases hx with rfl | hnp
  · exact (lt_irrefl (0 : O)) (positive_of_strict_rowOne hR h1 hlt hr)
  · exact hnp (rowOne_strict_principal hR h1 hlt hr)

end AdditiveRowOneGeneral

end LogicUnity.CrossRepo.RnAdditiveComponents
