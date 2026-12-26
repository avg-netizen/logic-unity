-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PatternLiftingContinuity; 18 of 48 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.ContinuityAnchors
import Alexander313.Carlson.PatternLifting

/-! # PatternLiftingContinuity

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PatternLifting:
`IsMinimal.continuous_of_lifting`, `exists_minimal_continuous`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace PatternLifting

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A minimal lifting inherits continuity from any continuous lifting on
the same arithmetic carrier. The competing lifting map may differ. -/
theorem IsMinimal.continuous_of_lifting
    {P Pplus : Str α} {Q R S : Str β} {h f g : α → β}
    (hM : IsMinimal P Pplus Q R h)
    (D : PatternLifting P Pplus Q R h f)
    (E : PatternLifting P Pplus Q S h g)
    (hU : S.U = R.U) (hS : Str.Continuous Q S) : Str.Continuous Q R :=
  hS.of_covering_id D.target_sub (hM S g hU E)

/-- A continuous candidate admits a minimal lifting on the same carrier,
and that minimal lifting remains continuous. -/
theorem exists_minimal_continuous
    {P Pplus : Str α} {Q Qplus : Str β} {h f : α → β}
    (D : PatternLifting P Pplus Q Qplus h f) (hC : Str.Continuous Q Qplus) :
    ∃ R : Str β, R.U = Qplus.U ∧ PatternLifting P Pplus Q R h f ∧
      IsMinimal P Pplus Q R h ∧ Str.Continuous Q R := by
  obtain ⟨R, hU, DR, hM⟩ := D.exists_minimal
  exact ⟨R, hU, DR, hM, hM.continuous_of_lifting DR D hU.symm hC⟩

end PatternLifting

end Alexander313.Carlson

end
