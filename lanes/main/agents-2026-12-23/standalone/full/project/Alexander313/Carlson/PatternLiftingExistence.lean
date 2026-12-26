-- Origin: alexander-open-problems-results, module Alexander313.Carlson.PatternLiftingExistence; 59 of 132 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.ArithmeticLiftingExistence
import Alexander313.Carlson.PatternLiftingConstruction
import Alexander313.Carlson.PatternLiftingContinuity
import Alexander313.Carlson.PatternLiftingNormalization

/-! # PatternLiftingExistence

4 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.PatternLifting:
`IsMinimal.continuous_of_continuous_source`, `exists_minimal_continuous_rat`.
-/

noncomputable section

namespace Alexander313.Carlson

namespace PatternLifting

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A continuous source rule lifts continuously along a continuous base
embedding, on any supplied arithmetic carrier. -/
theorem exists_continuous_of_arithmetic
    {P Pplus : Str α} {Q : Str β} {U : Finset β} {h f : α → β}
    (A : ArithmeticLifting P.U Pplus.U Q.U U h f)
    (hS : Pplus.IsPattern) (hQ : Q.IsPattern)
    (hC : Str.Continuous P Pplus) (hE : Str.ContinuousEmbedding P Q h) :
    ∃ R : Str β, R.U = U ∧ PatternLifting P Pplus Q R h f ∧ Str.Continuous Q R := by
  let D := A.normalizedData hS hQ hC hE
  have eplus := Pplus.map_isIso f A.mono
  have L : PatternLifting P Pplus Q D.candidate h f :=
    { source_pattern := hS
      target_pattern := D.candidate_isPattern
      source_sub := hC.1
      target_sub := D.candidate_target_sub
      arithmetic := A
      relations := by
        intro x hx y hy
        have hsource := D.candidate_source_sub.2 (f x) (eplus.mem hx) (f y) (eplus.mem hy)
        have himage := eplus.2.2 x hx y hy
        exact ⟨himage.1.trans hsource.1, himage.2.trans hsource.2⟩ }
  exact ⟨D.candidate, rfl, L, D.candidate_continuous⟩

/-- Lemma 12.6, pure case, on a fixed arithmetic carrier: a continuous
minimal pattern lifting exists and uses the supplied arithmetic map. -/
theorem exists_minimal_continuous_of_arithmetic
    {P Pplus : Str α} {Q : Str β} {U : Finset β} {h f : α → β}
    (A : ArithmeticLifting P.U Pplus.U Q.U U h f)
    (hS : Pplus.IsPattern) (hQ : Q.IsPattern)
    (hC : Str.Continuous P Pplus) (hE : Str.ContinuousEmbedding P Q h) :
    ∃ R : Str β, R.U = U ∧ PatternLifting P Pplus Q R h f ∧
      IsMinimal P Pplus Q R h ∧ Str.Continuous Q R := by
  obtain ⟨S, hSU, LS, hCS⟩ := exists_continuous_of_arithmetic A hS hQ hC hE
  obtain ⟨R, hRS, LR, hM, hCR⟩ := LS.exists_minimal_continuous hCS
  exact ⟨R, hRS.trans hSU, LR, hM, hCR⟩

/-- Every minimal lifting of a continuous source rule along a continuous
base embedding is continuous over the old target. -/
theorem IsMinimal.continuous_of_continuous_source
    {P Pplus : Str α} {Q Qplus : Str β} {h f : α → β}
    (hM : IsMinimal P Pplus Q Qplus h)
    (L : PatternLifting P Pplus Q Qplus h f)
    (hC : Str.Continuous P Pplus) (hE : Str.ContinuousEmbedding P Q h) :
    Str.Continuous Q Qplus := by
  obtain ⟨R, hU, LR, hCR⟩ :=
    exists_continuous_of_arithmetic L.arithmetic L.source_pattern L.base_target_pattern hC hE
  exact hM.continuous_of_lifting L LR hU hCR

/-- For rational labels, neither the arithmetic carrier nor the new source
map needs to be supplied. -/
theorem exists_minimal_continuous_rat
    {P Pplus Q : Str ℚ} {h : ℚ → ℚ}
    (hS : Pplus.IsPattern) (hQ : Q.IsPattern)
    (hC : Str.Continuous P Pplus) (hE : Str.ContinuousEmbedding P Q h) :
    ∃ (R : Str ℚ) (f : ℚ → ℚ), PatternLifting P Pplus Q R h f ∧
      IsMinimal P Pplus Q R h ∧ Str.Continuous Q R := by
  have hmem : ∀ x ∈ P.U, h x ∈ Q.U := by
    intro x hx
    exact hE.2.1.1 (hE.1.mem hx)
  obtain ⟨U, f, A⟩ := ArithmeticLifting.exists_rat hC.1.1 hC.2.1 hE.1.2.1 hmem
  obtain ⟨R, _, L, hM, hCR⟩ := exists_minimal_continuous_of_arithmetic A hS hQ hC hE
  exact ⟨R, f, L, hM, hCR⟩

end PatternLifting

end Alexander313.Carlson

end
