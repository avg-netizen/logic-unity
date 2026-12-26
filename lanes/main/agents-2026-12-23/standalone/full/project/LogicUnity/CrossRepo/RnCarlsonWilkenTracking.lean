-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCarlsonWilkenTracking; 16 of 1000 lines, cut by cut.py.
-- Author: Gemini Web (note A-R1102, which presents the file).
import LogicUnity.CrossRepo.RnKappaIndex

/-! # RnCarlsonWilkenTracking

2 of the 50 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCarlsonWilkenTracking:
`not_rowTwo_of_min1`.
-/

namespace LogicUnity.CrossRepo.RnCarlsonWilkenTracking

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open LogicUnity.CrossRepo.RnKappaIndex (Laws Min1 IsLh LimitOfWalls Wall root root_mem root_min rows1_trans limit_min1)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall rows_le rows_refl rows2_rows1)

open scoped Ordinal

section Lemma31

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- **Carlson 2009 Lemma 7.5 / Wilken 2021 Lemma 3.1 (cofinal form).**
Every proper `<₂`-source `a` has cofinally many strict `<₁`-predecessors. -/
theorem rowTwo_source_cofinal_rowOne (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {a b : Ord} (hab : a < b) (h : R 2 a b) :
    ∀ u < a, ∃ x, u < x ∧ x < a ∧ R 1 x a := by
  intro u hu
  obtain ⟨x, hxa, hux, hx1⟩ := strict_higher_incoming_rowOne hR h1 (le_refl 2) h2 hab h u hu
  exact ⟨x, hux, hxa, hx1⟩

/-- **Global non-`<₂`-source property of `≤₁`-minimal ordinals.**
No `≤₁`-minimal ordinal `κ` is a proper `<₂`-source in any `presents A ad R` with `A 1, A 2`. -/
theorem not_rowTwo_of_min1 (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {κ β : Ord} (hκ : Min1 (R 1) κ) (hlt : κ < β) : ¬ R 2 κ β := by
  intro h2κ
  have hpos : 0 < κ := (strict_row_source_isLimit hR two_pos h2 hlt h2κ).bot_lt
  obtain ⟨x, -, hxκ, hx1⟩ := rowTwo_source_cofinal_rowOne hR h1 h2 hlt h2κ 0 hpos
  exact hκ x hxκ hx1

end Lemma31

end LogicUnity.CrossRepo.RnCarlsonWilkenTracking
