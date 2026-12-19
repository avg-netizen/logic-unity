import LogicUnity.CrossRepo.DotWilkenHeightCyclePower

namespace LogicUnity.CrossRepo.DotWilkenBridgeCycleTransport
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel1_le rel1_between admissible_epsilon proper_rel1_dvd)
open RnCarlsonRecurrence DotWilkenHeight

noncomputable def cell (a q r : O) : O := a*q+r

theorem cell_order {a q q' r s : O} (p : 0<a) (l : q<q') (ra : r<a) :
    cell a q r<cell a q' s := by
  unfold cell
  exact ((add_lt_add_iff_left _).2 ra).trans_le
    ((mul_add_one a q).symm.le.trans
      (((mul_le_mul_iff_right₀ p).2 (Order.add_one_le_of_lt l)).trans le_self_add))

/-- Relative row one in the noncritical part of the first cycle
is independent of the choice of epsilon base above all coordinates. -/
theorem first_cycle_row1_transport {a b q q' r s : O} (ea : (ω:O)^a=a) (eb : (ω:O)^b=b)
    (qa : q<a) (qb : q<b) (ra : r<a) (rb : r<b) (sa : s<a) (sb : s<b) :
    rel1 a (cell a q r) (cell a q' s) ↔ rel1 b (cell b q r) (cell b q' s) := by
  suffices step : ∀ {a b : O}, (ω:O)^a=a → (ω:O)^b=b → q<a → q<b →
      r<a → r<b → s<a → s<b → rel1 a (cell a q r) (cell a q' s) →
        rel1 b (cell b q r) (cell b q' s) by
    exact ⟨step ea eb qa qb ra rb sa sb,step eb ea qb qa rb ra sb sa⟩
  intro a b ea eb qa qb ra rb sa sb H
  have ap := zero_lt_one.trans (admissible_epsilon ea).1
  have bp := zero_lt_one.trans (admissible_epsilon eb).1
  rcases (rel1_le H).lt_or_eq with lt|eq
  · have rz : r=0 := by
      by_contra z
      exact no_grid_between_successive ap
        (lt_add_of_pos_right _ (pos_iff_ne_zero.2 z)) ((add_lt_add_iff_left _).2 ra)
        (proper_rel1_dvd ap lt H)
    subst r
    rcases eq_zero_or_pos q with rfl|p
    · have Z : rel1 a 0 (cell a q' s) := by simpa [cell] using H
      have L : 0<cell a q' s := by simpa [cell] using lt
      exact ((strict_rel1_pos ap L Z).false).elim
    · obtain ⟨d,j,E⟩ := exact_last_power p
      have da : d<a := ((right_le_opow d one_lt_omega0).trans (E ▸ Ordinal.le_mul_left _ (zero_le.trans_lt (lt_add_one j)))).trans_lt qa
      have La : Order.IsSuccLimit a := ea ▸ isSuccLimit_omega0_opow ap
      have Lb : Order.IsSuccLimit b := eb ▸ isSuccLimit_omega0_opow bp
      have A := (relative_cell_classifier La (qa.trans_eq ea.symm) p d j E).2
      have B := (relative_cell_classifier Lb (qb.trans_eq eb.symm) p d j E).2
      have W : cell a q' s≤a*q+d := A.2 (by simpa [cell] using H)
      have qeq : q'=q := by
        rcases lt_trichotomy q q' with l|e|l
        · have C : a*q+a≤cell a q' s := (mul_add_one a q).symm.le.trans
            (((mul_le_mul_iff_right₀ ap).2 (Order.add_one_le_of_lt l)).trans le_self_add)
          exact (((add_lt_add_iff_left _).2 da).trans_le C).not_ge W |>.elim
        · exact e.symm
        · exact ((cell_order ap (s:=0) l sa).not_ge (rel1_le H)).elim
      subst q'
      have S : s≤d := (add_le_add_iff_left _).1 W
      simpa only [cell,add_zero] using
        rel1_between (le_self_add : b*q≤b*q+s) ((add_le_add_iff_left _).2 S) B.1
  · have eqQ : q=q' := by
      rcases lt_trichotomy q q' with l|e|l
      · exact (cell_order ap l ra).ne eq |>.elim
      · exact e
      · exact (cell_order ap l sa).ne eq.symm |>.elim
    subst q'
    have eqR : r=s := add_left_cancel eq
    subst s
    exact DotAnswerCoreWall.rel1_refl b _

/-- Translation to any finite restart retains the same usable
fragment, and the result does not assert crossing the critical grid. -/
theorem within_restarted_cycle_row1_transport {a b q q' r s : O} (ea : (ω:O)^a=a)
    (eb : (ω:O)^b=b) (m n : ℕ) (qa : q<a) (qb : q<b)
    (ra : r<a) (rb : r<b) (sa : s<a) (sb : s<b) :
    rel1 a ((a*(a+1))*(m:O)+cell a q r) ((a*(a+1))*(m:O)+cell a q' s) ↔
    rel1 b ((b*(b+1))*(n:O)+cell b q r) ((b*(b+1))*(n:O)+cell b q' s) := by
  have ap := zero_lt_one.trans (admissible_epsilon ea).1
  have bp := zero_lt_one.trans (admissible_epsilon eb).1
  have A := (relative_grid_restart ap (dvd_mul_of_dvd_left (dvd_mul_right a _) _)
      (relative_cycle_wall_mul_nat ea m) (cell a q r) (cell a q' s)).1
  have B := (relative_grid_restart bp (dvd_mul_of_dvd_left (dvd_mul_right b _) _)
      (relative_cycle_wall_mul_nat eb n) (cell b q r) (cell b q' s)).1
  exact A.trans ((first_cycle_row1_transport ea eb qa qb ra rb sa sb).trans B.symm)

set_option pp.fullNames true in
#print axioms first_cycle_row1_transport
set_option pp.fullNames true in
#print axioms within_restarted_cycle_row1_transport
/-- Carry at the moving critical coefficient, with the exact bound
on the transported residue. Compare α²+r to β²+r, not α·α to β·α. -/
theorem first_cycle_critical_reach {a r : O} (ea : (ω:O)^a=a) :
    rel1 a (a*a) (a*a+r) ↔ r≤a := by
  have ap := zero_lt_one.trans (admissible_epsilon ea).1
  have L : Order.IsSuccLimit a := ea ▸ isSuccLimit_omega0_opow ap
  obtain ⟨_,H,_⟩ := relative_first_crossing_cell L
  rw [ea] at H
  exact ⟨fun R => (add_le_add_iff_left _).1 (H.2 R),
    fun le => rel1_between le_self_add ((add_le_add_iff_left _).2 le) H.1⟩

/-- Literal coefficient preservation fails as soon as a previous
critical coefficient is put below the new critical coefficient.
The source reaches the next grid at its own base but not at the larger base. -/
theorem literal_same_coefficient_fails_at_moving_cut {a b : O}
    (ea : (ω:O)^a=a) (eb : (ω:O)^b=b) (ab : a<b) :
    rel1 a (a*a) (a*(a+1)) ∧ ¬rel1 b (b*a) (b*(a+1)) := by
  constructor
  · rw [mul_add_one]
    exact (first_cycle_critical_reach ea).2 le_rfl
  · intro H
    have bp := zero_lt_one.trans (admissible_epsilon eb).1
    have ap := zero_lt_one.trans (admissible_epsilon ea).1
    have L : Order.IsSuccLimit b := eb ▸ isSuccLimit_omega0_opow bp
    have Eq : a=(ω:O)^a*(0+1) := by rw [zero_add,mul_one,ea]
    have T := (relative_cell_classifier L (ab.trans_eq eb.symm) ap a 0 Eq).2
    have G := T.2 H
    rw [mul_add_one] at G
    exact ab.not_ge ((add_le_add_iff_left _).1 G)

set_option pp.fullNames true in
#print axioms first_cycle_critical_reach
set_option pp.fullNames true in
#print axioms literal_same_coefficient_fails_at_moving_cut
end LogicUnity.CrossRepo.DotWilkenBridgeCycleTransport
