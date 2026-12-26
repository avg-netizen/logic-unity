-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgeCellFold; 80 of 104 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCellClassifier
import LogicUnity.CrossRepo.NativeMuFirstLevelDischarge

/-! # DotWilkenBridgeCellFold

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgeCellFold:
`relative_square_rebase`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgeCellFold

open Ordinal

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl proper_rel1_dvd admissible_epsilon)

open DotWilkenHeight (relative_cell_classifier exact_last_power relative_first_between rel2_refl strict_rel1_pos no_dvd_in_cell)

open RelativeMinShift (rel1_zero_eq)

open RelativeBelowEpsilon (no_rel2_below_nextEps)

open RelativeBelowEpsilonCaps (addIndec_of_eps)

open NativeMuFirstLevel (nextEps_spec eps_principal eps_limit)

open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)

open RnKappaIndex (Min1 IsLh)

/-- In the square chart, the reduced first row depends on the
quotients and the displayed remainders, not on the epsilon base. -/
def CellRow (q r s t : O) : Prop :=
    (q=s ∧ r=t) ∨ (q=s ∧ r=0 ∧ 0<q ∧ ∃ d j : O, q=(ω:O)^d*(j+1) ∧ t≤d)

private theorem grid_min {α q : O} (ep : (ω:O)^α=α) (qa : q<α) (p : 0<q) :
    Min1 (rel1 α) (α*q) := (DotWilkenHeight.relative_cell_classifier_eps ep qa p).choose_spec.2.2

private theorem grid_interval_lt {α q s r : O} (p : 0<α) (qs : q<s) (ra : r<α) :
    α*q+r < α*s := by
  calc α*q+r < α*q+α := (add_lt_add_iff_left _).2 ra
    _ = α*(q+1) := (mul_add_one _ _).symm
    _ ≤ α*s := (Ordinal.isNormal_mul_right p).monotone (Order.add_one_le_of_lt qs)

theorem relative_row1_cell_iff {α q r s t : O} (ep : (ω:O)^α=α)
    (qa : q<α) (ra : r<α) (sa : s<α) (ta : t<α) :
    rel1 α (α*q+r) (α*s+t) ↔ CellRow q r s t := by
  have p := (addIndec_of_eps ep).pos
  have lim := eps_limit ep p
  constructor
  · intro row
    have eq : q=s := by
      rcases lt_trichotomy q s with l|e|g
      · exact False.elim (grid_min ep sa (zero_le.trans_lt l) _
          (grid_interval_lt p l ra) (relative_first_between
            (grid_interval_lt p l ra).le le_self_add row))
      · exact e
      · exact False.elim ((grid_interval_lt p g ta).not_ge
          ((rel1_le row).trans' le_self_add))
    subst s
    have rt : r≤t := (add_le_add_iff_left (α*q)).1 (rel1_le row)
    rcases rt.lt_or_eq with lt|e
    · have z : r=0 := by
        by_contra nz
        exact no_dvd_in_cell p (dvd_mul_right _ _)
          ((lt_add_iff_pos_right _).2 (pos_iff_ne_zero.2 nz))
          ((add_lt_add_iff_left _).2 ra)
          (proper_rel1_dvd p ((add_lt_add_iff_left _).2 lt) row)
      subst r
      rw [add_zero] at row
      have qp : 0<q := by
        by_contra! no
        rw [nonpos_iff_eq_zero.1 no,mul_zero,zero_add] at row
        exact lt.ne' (rel1_zero_eq p row)
      obtain ⟨d,j,e⟩ := exact_last_power qp
      have w := (relative_cell_classifier lim (qa.trans_eq ep.symm) qp d j e).2
      exact Or.inr ⟨rfl,rfl,qp,d,j,e,(add_le_add_iff_left _).1 (w.2 row)⟩
    · exact Or.inl ⟨rfl,e⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,qp,d,j,e,td⟩)
    · exact rel1_refl _ _
    · rw [add_zero]
      exact relative_first_between le_self_add ((add_le_add_iff_left _).2 td)
        (relative_cell_classifier lim (qa.trans_eq ep.symm) qp d j e).2.1

theorem relative_row2_cell_iff {α q r s t : O} (ep : (ω:O)^α=α)
    (qa : q<α) (ra : r<α) (sa : s<α) (ta : t<α) :
    rel2 α (α*q+r) (α*s+t) ↔ q=s ∧ r=t := by
  have p := addIndec_of_eps ep
  have bound : α*q+r < nextEps α :=
    (eps_principal (nextEps_isEps α)).1
      ((eps_principal (nextEps_isEps α)).2 (lt_nextEps α) (qa.trans (lt_nextEps α)))
      (ra.trans (lt_nextEps α))
  constructor
  · intro R
    have e : α*q+r=α*s+t := by
      rcases (rel2_le R).lt_or_eq with lt | e
      · exact (bound.not_ge (no_rel2_below_nextEps p (nextEps_spec α) lt R)).elim
      · exact e
    have e' : q=s := by
      rcases lt_trichotomy q s with l|e'|g
      · exact False.elim ((grid_interval_lt p.pos l ra).not_ge (e ▸ le_self_add))
      · exact e'
      · exact False.elim ((grid_interval_lt p.pos g ta).not_ge (e.symm ▸ le_self_add))
    subst s
    exact ⟨rfl,add_left_cancel e⟩
  · rintro ⟨rfl,rfl⟩
    exact rel2_refl _ _

theorem relative_square_rebase {α β q r s t : O} (ae : (ω:O)^α=α) (be : (ω:O)^β=β)
    (qa : q<α) (ra : r<α) (sa : s<α) (ta : t<α)
    (qb : q<β) (rb : r<β) (sb : s<β) (tb : t<β) :
    (rel1 α (α*q+r) (α*s+t) ↔ rel1 β (β*q+r) (β*s+t)) ∧
    (rel2 α (α*q+r) (α*s+t) ↔ rel2 β (β*q+r) (β*s+t)) :=
  ⟨(relative_row1_cell_iff ae qa ra sa ta).trans (relative_row1_cell_iff be qb rb sb tb).symm,
   (relative_row2_cell_iff ae qa ra sa ta).trans (relative_row2_cell_iff be qb rb sb tb).symm⟩

end LogicUnity.CrossRepo.DotWilkenBridgeCellFold
