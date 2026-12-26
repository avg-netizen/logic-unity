-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAdditiveComponents; 37 of 861 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnRowKComponents

/-! # RnAdditiveComponents

6 of the 82 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnAdditiveComponents:
`additive_rowOne_eq_of_zero_or_not_principal`, `addR1_laws`, `addR1_closed`.
-/

namespace LogicUnity.CrossRepo.RnAdditiveComponents

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open Order (IsSuccLimit)

open LogicUnity.CrossRepo.RnKappaIndex (Laws Closed Wall Min1 IsLh BoundedReach root IsKappaIndex root_mem root_le_of root_le root_min wall_of_isLh lh_lt_of_lt lh_lt_iff lh_injective root_eq_of_isLh exists_isLh)

open LogicUnity.CrossRepo.RnRowKComponents (rowOne_closed_right rowTwo_closed_right MinK rootK IsLhK rootK_mem rootK_le rootK_le_self rootK_minK exists_lh2_of_bddAbove_rowOne)

open LogicUnity.CrossRepo.R3FirstLaws (rowTwo_preds_related third_source_rowTwo_cofinal third_source_limit_of_rowTwo_limits)

open scoped Ordinal

private abbrev O := Ordinal.{0}

section AdditiveRowOneGeneral

variable {R : Rows} {A : ℕ → Prop}

/-- Row 1 of any presentation admitting row 1 satisfies `Laws (R 1)`. -/
theorem rowOne_laws (hR : presents A true R) (h1 : A 1) : Laws (R 1) where
  refl a := row_reflexive hR one_pos h1 a
  le h := presented_row_le hR h1 h
  trans h12 h23 := rowOne_transitive hR h1 h12 h23
  between h13 h12 h23 := rowOne_between hR h1 h12 h23 h13

/-- Row 1 of any presentation admitting row 1 satisfies `Closed (R 1)`. -/
theorem rowOne_closed (hR : presents A true R) (h1 : A 1) : Closed (R 1) := by
  intro κ L hκL hcof
  by_cases hκ : κ = L
  · rw [hκ]; exact row_reflexive hR one_pos h1 L
  · have hlt : κ < L := lt_of_le_of_ne hκL hκ
    let S : Set O := {y | y < L ∧ R 1 κ y}
    have hS_ne : S.Nonempty := ⟨κ, hlt, row_reflexive hR one_pos h1 κ⟩
    have hS_bdd : BddAbove S := ⟨L, fun _ hy => hy.1.le⟩
    have hsup : sSup S = L := by
      apply le_antisymm (csSup_le hS_ne fun _ hy => hy.1.le)
      by_contra hlt'
      obtain ⟨y, hy1, hy2, hry⟩ := hcof (sSup S) (lt_of_not_ge hlt')
      exact hy1.not_ge (le_csSup hS_bdd ⟨hy2, hry⟩)
    rw [← hsup]
    exact rowOne_closed_right hR h1 hS_ne hS_bdd (fun _ hy => hy.2)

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

section AdditiveR1Calibration

variable {Q : Rows}

theorem addR1_laws (hQ : presents (· ≤ 1) true Q) : Laws (Q 1) :=
  rowOne_laws hQ le_rfl

theorem addR1_closed (hQ : presents (· ≤ 1) true Q) : Closed (Q 1) :=
  rowOne_closed hQ le_rfl

end AdditiveR1Calibration

end LogicUnity.CrossRepo.RnAdditiveComponents
