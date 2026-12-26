-- Origin: alexander-open-problems-results, module Alexander313.Carlson.RationalExactness; 49 of 144 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Alexander313.Carlson.Exactness
import Alexander313.Carlson.RationalRecognition

/-! # RationalExactness

14 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Finite.RationalPresentation:
`restrict`, `initialSpan`, `instDecidableToStrIsPattern`, `checkPattern`, `checkPattern_eq_true`,
`checkInitialSpanCorrect`, `checkExact`, `checkExact_eq_true`, `checkExact_sound`, `checkExact_complete`.
-/

namespace Alexander313.Carlson.Finite.RationalPresentation

/-- Restrict the finite carrier while preserving the original edge tables. -/
def restrict (Q : RationalPresentation) (U : Finset ℚ) : RationalPresentation :=
  ⟨U, Q.r₁, Q.r₂⟩

@[simp] theorem restrict_U (Q : RationalPresentation) (U : Finset ℚ) :
    (Q.restrict U).U = U := rfl

@[simp] theorem toStr_restrict (Q : RationalPresentation) (U : Finset ℚ) :
    (Q.restrict U).toStr = Q.toStr.restrict U := rfl

/-- Compute the initial span, including the empty source carrier. -/
def initialSpan (Q : RationalPresentation) (U : Finset ℚ) : RationalPresentation :=
  Q.restrict (Q.U.filter (fun x => ∃ p ∈ U, x ≤ p))

@[simp] theorem toStr_initialSpan (Q : RationalPresentation) (U : Finset ℚ) :
    (Q.initialSpan U).toStr = Q.toStr.initialSpan U := rfl

set_option synthInstance.maxSize 1024 in
/-- Decide the eight original finite pattern axioms on a rational carrier. -/
instance instDecidableToStrIsPattern (Q : RationalPresentation) : Decidable Q.toStr.IsPattern :=
  decidable_of_iff _ (Str.isPattern_iff_conditions Q.toStr).symm

def checkPattern (Q : RationalPresentation) : Bool := decide Q.toStr.IsPattern

@[simp] theorem checkPattern_eq_true (Q : RationalPresentation) :
    Q.checkPattern = true ↔ Q.toStr.IsPattern := by
  simp only [checkPattern, decide_eq_true_eq]

/-- A finite check of the original initial-span 1-correctness obligation. -/
def checkInitialSpanCorrect (Q : RationalPresentation) (U : Finset ℚ) : Bool :=
  decide (∀ x ∈ (Q.initialSpan U).U, ∀ y ∈ Q.U,
    Q.toStr.r₁ x y → y ∈ (Q.initialSpan U).U)

@[simp] theorem checkInitialSpanCorrect_eq_true (Q : RationalPresentation) (U : Finset ℚ) :
    Q.checkInitialSpanCorrect U = true ↔
      Str.KCorrect (Q.toStr.initialSpan U) Q.toStr .one := by
  rw [Str.initialSpan_correct_iff]
  simp only [checkInitialSpanCorrect, decide_eq_true_eq, ← toStr_initialSpan, toStr_U]

/-- Recognize exactness with the original generation certificate code. -/
def checkExact (P Q : RationalPresentation) (code : ℕ) : Bool :=
  Q.checkPattern && checkGeneration P (Q.initialSpan P.U) code &&
    Q.checkInitialSpanCorrect P.U

@[simp] theorem checkExact_eq_true (P Q : RationalPresentation) (code : ℕ) :
    checkExact P Q code = true ↔ Q.toStr.IsPattern ∧
      checkGeneration P (Q.initialSpan P.U) code = true ∧
      Str.KCorrect (Q.toStr.initialSpan P.U) Q.toStr .one := by
  simp only [checkExact, Bool.and_eq_true, checkPattern_eq_true,
    checkInitialSpanCorrect_eq_true, and_assoc]

/-- Soundness for the original `Str.Exact`, not a substitute predicate. -/
theorem checkExact_sound {P Q : RationalPresentation} {code : ℕ}
    (h : checkExact P Q code = true) : Str.Exact P.toStr Q.toStr := by
  obtain ⟨hQ, hd, hc⟩ := (checkExact_eq_true P Q code).mp h
  exact ⟨hQ, by simpa only [toStr_initialSpan, toStr_U] using checkGeneration_sound hd, hc⟩

/-- Every exact rational subpattern has an accepted original generation code. -/
theorem checkExact_complete {P Q : RationalPresentation} (d : Str.Exact P.toStr Q.toStr) :
    ∃ code, checkExact P Q code = true := by
  obtain ⟨code, hc⟩ := checkGeneration_complete
    (show Str.Generates P.toStr (Q.initialSpan P.U).toStr from d.generates)
  exact ⟨code, (checkExact_eq_true P Q code).mpr ⟨d.pattern, hc, d.correct⟩⟩

end Alexander313.Carlson.Finite.RationalPresentation
