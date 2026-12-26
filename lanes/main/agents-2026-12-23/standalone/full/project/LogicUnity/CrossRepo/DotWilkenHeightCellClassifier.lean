-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightCellClassifier; 68 of 82 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCellReflection
import LogicUnity.CrossRepo.DotWilkenHeightTrailingPower

/-! # DotWilkenHeightCellClassifier

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`relative_cell_classifier`, `relative_cell_classifier_eps`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel1_refl admissible_epsilon)

open RnKappaIndex (Min1 IsLh Wall)

private theorem tail_power_le {q r j : O} (E:q=(ω:O)^r*(j+1)) : (ω:O)^r≤q := by
  rw [E]
  calc (ω:O)^r = (ω:O)^r*1 := (mul_one _).symm
       _ ≤ _ := mul_le_mul_right (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j))) _

/-- Exact initial relative row-one geometry up to quotient ω^ρ.
No bound on the complexity of the Cantor normal form is used. -/
theorem relative_cell_classifier {ρ q : O} (L : Order.IsSuccLimit ρ)
    (qh : q<(ω:O)^ρ) (qp : 0<q) :
    ∀ r j, q=(ω:O)^r*(j+1) →
      Min1 (rel1 ρ) (ρ*q) ∧ IsLh (rel1 ρ) (ρ*q) (ρ*q+r) := by
  have p : 0<ρ := pos_iff_ne_zero.2 L.ne_bot
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro r j E
    have rρ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
      ((tail_power_le E).trans_lt qh)
    have no (i : O) (iq : i<q) : ¬rel1 ρ (ρ*i) (ρ*(i+1)) := by
      intro z
      rcases eq_zero_or_pos i with rfl|pI
      · rw [mul_zero,zero_add,mul_one] at z
        exact (strict_rel1_pos p p z).false
      · obtain ⟨s,k,S⟩ := exact_last_power pI
        have sh : s<ρ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
          ((tail_power_le S).trans_lt (iq.trans qh))
        have H := (ih i iq (iq.trans qh) pI s k S).2
        have zle := H.2 z
        rw [mul_add_one] at zle
        exact ((add_lt_add_iff_left _).2 sh).not_ge zle
    have M := previous_cells_minimal_at_grid p no
    have reach : rel1 ρ (ρ*q) (ρ*q+r) := by
      apply relative_cell_reaches_of_cofinal p rρ.le M (mul_pos p qp)
      intro s sr y yq
      have iq := (Ordinal.lt_mul_iff_div_lt p.ne').1 yq
      obtain ⟨i,il,id,yi⟩ := earlier_divisible_cofinal_of_last_power E sr (y/ρ) iq
      have ip : 0 < i := zero_le.trans_lt yi
      obtain ⟨u,k,U⟩ := exact_last_power ip
      have su := (exact_last_power_dvd_iff U).1 id
      have H := (ih i il (il.trans qh) ip u k U).2
      exact ⟨ρ*i,(mul_lt_mul_iff_right₀ p).2 il,dvd_mul_right _ _,
        (Ordinal.lt_mul_iff_div_lt p.ne').2 yi,
        relative_first_between le_self_add ((add_le_add_iff_left _).2 su) H.1⟩
    refine ⟨M,reach,?_⟩
    intro y R
    by_contra! LT
    let i := (ω:O)^r*j
    have iq : i<q := by
      change (ω:O)^r*j<q
      rw [E]
      exact (mul_lt_mul_iff_right₀ (Ordinal.opow_pos r Ordinal.omega0_pos)).2 (lt_add_one _)
    have R' := relative_first_between
      (show ρ*q≤ρ*q+(r+1) from le_self_add)
      (show ρ*q+(r+1)≤y by rw [←add_assoc]; exact Order.add_one_le_of_lt LT) R
    obtain ⟨z,iz,zq,Z⟩ := relative_cell_pull_pair p iq rρ reach R'
    have zp := zero_le.trans_lt iz
    obtain ⟨u,k,U⟩ := exact_last_power zp
    have fit := (ih z zq (zq.trans qh) zp u k U).2.2 Z
    have ru := (add_le_add_iff_left _).1 fit
    exact no_grid_between_successive (Ordinal.opow_pos r Ordinal.omega0_pos) iz
      (by rw [←mul_add_one,←E]; exact zq) ((exact_last_power_dvd_iff U).2 ru)

theorem relative_cell_classifier_eps {α q : O} (ep : (ω:O)^α=α) (qh:q<α) (qp:0<q) :
    ∃ r<α, IsLh (rel1 α) (α*q) (α*q+r) ∧ Min1 (rel1 α) (α*q) := by
  obtain ⟨r,j,E⟩ := exact_last_power qp
  have L := RnCarlsonRecurrence.isSuccLimit_omega0_opow
    (zero_lt_one.trans (admissible_epsilon ep).1)
  have hq := qh.trans_eq ep.symm
  exact ⟨r,(Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 ((tail_power_le E).trans_lt hq),
    (relative_cell_classifier (ep ▸ L) hq qp r j E).2,
    (relative_cell_classifier (ep ▸ L) hq qp r j E).1⟩

end LogicUnity.CrossRepo.DotWilkenHeight
