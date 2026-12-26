-- Origin: alexander-open-problems-results, module Alexander313.Carlson.LeastCopyAgreement; 11 of 45 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.UnconditionalRealization

/-! # LeastCopyAgreement

1 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson:
`Str.Valid.least_copy_agrees`.
-/

noncomputable section

namespace Alexander313.Carlson

/-- Actual least realizations of a valid rational rule use the same
ordinal labels on the old carrier. This applies in particular to every
generated extension, since generation has already been proved valid. -/
theorem Str.Valid.least_copy_agrees {P Q : Str ℚ} (d : Str.Valid P Q)
    (A : PatternRealization P) (B : PatternRealization Q) :
    ∀ x ∈ P.U, B.label x = A.label x := by
  obtain ⟨g, hg, hfix⟩ := d.2 A.label A.seed_covering
  intro x hx
  have hle := B.seed_minimal hg (d.1.1 hx)
  rw [hfix x hx] at hle
  exact hle.antisymm (A.seed_minimal (B.seed_covering.mono d.1) hx)

end Alexander313.Carlson

end
