import LogicUnity.CrossRepo.DotWilkenHeightPeriodLimit

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 admissible_epsilon proper_rel1_dvd)
open RnKappaIndex (Wall Min1 IsLh)
open RnCarlson2016Part1Sec2

/-- The first repeated wall has one genuine extra residue at its ω jump.
The lower and upper parts both use the exact single-period criterion. -/
theorem relative_first_cycle_limit_exact_lh {α : O} (ep : (ω:O)^α=α) :
    let d := α*(α+1)
    let L := d*ω
    Min1 (rel1 α) L ∧ IsLh (rel1 α) L (L+α+1) ∧ Wall (rel1 α) (L+α+1) := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  let d := α*(α+1)
  let L := d*ω
  let c := α*α
  let b := L+α
  have dp : 0<d := mul_pos p (zero_le.trans_lt (lt_add_one _))
  have D : α∣d := dvd_mul_right _ _
  have LD : α∣L := dvd_mul_of_dvd_left D _
  have CD : α∣c := dvd_mul_right _ _
  have BD : α∣b := dvd_add LD (dvd_refl _)
  have W := first_relative_cycle_wall ep
  have M : Min1 (rel1 α) L := fun x h=>relative_period_limit_no_incoming p dp D W h le_rfl
  have limit := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow p
  obtain ⟨_,CR,_⟩ := relative_first_crossing_cell limit
  rw [ep] at CR
  have rc : rel1 α c (c+α) := CR.1
  have Eq : c+α=d := (mul_add_one _ _).symm
  have rel_at : rel1 α L (b+1) := by
    apply (relative_period_limit_pull_iff p dp D W).2
    refine ⟨le_self_add.trans le_self_add,?_⟩
    intro Y YB YC
    let g (z : O) := c+(z-L)
    have YL (x : O) (m : x∈Y) : L+(x-L)=x := Ordinal.add_sub_cancel_of_le (YB _ m).1
    have gb (x : O) (m : x∈Y) : g x≤d := by
      rw [←Eq]
      apply (add_le_add_iff_left c).2
      exact (add_le_add_iff_left L).1 ((YL _ m).trans_le (Order.le_of_lt_succ (YB _ m).2))
    refine ⟨g,⟨YC,⟨?_,?_⟩,?_⟩,gb⟩
    · intro x xx y yy lt
      exact (add_lt_add_iff_left c).2 ((add_lt_add_iff_left L).1
        ((YL _ xx).trans_lt (lt.trans_eq (YL _ yy).symm)))
    · intro x xx y yy i ih
      change fOp α i x=y ↔ fOp α i (c+(x-L))=c+(y-L)
      conv_lhs => rw [←YL _ xx,←YL _ yy]
      rw [relative_fOp_shift_grid p LD,relative_fOp_shift_grid p CD,add_right_inj,add_right_inj]
    · intro x xx y yy
      constructor
      · intro r
        rcases (rel1_le r).lt_or_eq with xy|e
        · have xd := proper_rel1_dvd p xy r
          have xL : x=L := by
            by_contra e
            obtain ⟨j,J⟩ := LD
            have X1 : α*j<x := (J.symm.trans_le (YB x xx).1).lt_of_ne
              (fun h=>e (h.symm.trans J.symm))
            have X2 : x<α*j+α := by
              have yB := Order.le_of_lt_succ (YB _ yy).2
              change y≤L+α at yB
              rw [J] at yB
              exact xy.trans_le yB
            exact no_grid_between_successive p X1 X2 xd
          change rel1 α (c+(x-L)) (c+(y-L))
          rw [xL,Ordinal.sub_self,add_zero]
          exact relative_first_between le_self_add (Eq ▸ gb _ yy) rc
        · subst y
          exact DotAnswerCoreWall.rel1_refl _ _
      · intro r
        rcases (rel2_le r).lt_or_eq with xy|e
        · have ⟨q,Q⟩ := LD
          have zB : y≤b := Order.le_of_lt_succ (YB y yy).2
          rcases zB.lt_or_eq with l|eq
          · have ly : L<y := (YB _ xx).1.trans_lt xy
            rw [Q] at ly
            change y<L+α at l
            rw [Q] at l
            exact False.elim (no_rel2_in_cell p xy ly l r)
          · have BForm : b=α*(q+1) := by change L+α=_; rw [Q,mul_add_one]
            rw [eq,BForm] at xy r
            exact False.elim (no_proper_rel2_into_succ_multiple p xy r)
        · subst y
          exact rel2_refl _ _
  have stop : ¬rel1 α L (b+1+1) := by
    intro reach
    let Y : Finset O := {L,b,b+1}
    have mL : L∈Y := by simp [Y]
    have mb : b∈Y := by simp [Y]
    have m1 : b+1∈Y := by simp [Y]
    have F0 : fOp α 0 (b+1)=b := by
      obtain ⟨q,Q⟩ := BD
      rw [Q,fOp_of_mul_add a1,if_neg one_ne_zero]
    have YC : IsRhoClosed α (↑Y:Set O) := by
      apply (lemma_2_2_3_f0 p).2
      intro x hx
      rcases (by simpa [Y] using hx : x=L ∨ x=b ∨ x=b+1) with rfl|rfl|rfl
      · rwa [(fOp_zero_eq_self_iff_dvd p).2 LD]
      · rwa [(fOp_zero_eq_self_iff_dvd p).2 BD]
      · rwa [F0]
    have LB : L<b := lt_add_of_pos_right _ p
    have YB (x : O) (hx : x∈Y) : L≤x ∧ x<b+1+1 := by
      rcases (by simpa [Y] using hx : x=L ∨ x=b ∨ x=b+1) with rfl|rfl|rfl
      · exact ⟨le_rfl,(LB.trans (lt_add_one _)).trans (lt_add_one _)⟩
      · exact ⟨LB.le,(lt_add_one _).trans (lt_add_one _)⟩
      · exact ⟨LB.le.trans le_self_add,lt_add_one _⟩
    obtain ⟨g,G,B⟩ := (relative_period_limit_pull_iff p dp D W).1 reach |>.2 Y YB YC
    have G' : DotAnswerCoreWall.Cover α (rel1 α) (rel2 α) ∅ Y g :=
      ⟨by simpa using G,by simp⟩
    have db := (cover_pin_rem p G' (Finset.mem_union_right _ mb)).2
    have dg : α∣g b := (rem_eq_zero_iff_dvd p).1 (db.trans ((rem_eq_zero_iff_dvd p).2 BD))
    have bs : g b<d := (G.2.1.1 mb m1 (lt_add_one _)).trans_le (B _ m1)
    obtain ⟨j,J⟩ := dg
    have J' : j≤α := Order.le_of_lt_succ ((mul_lt_mul_iff_right₀ p).1 (J.symm.trans_lt bs))
    have y1 := (G.2.2 L mL (b+1) m1).1 rel_at
    have r := relative_first_between (G.2.1.1 mL mb LB).le (G.2.1.1 mb m1 (lt_add_one _)).le y1
    exact low_grid_is_minimum ep J' _ (J ▸ (G.2.1.1 mL mb LB)) (J ▸ r)
  have H : IsLh (rel1 α) L (b+1) := by
    refine ⟨rel_at,?_⟩
    intro y yh
    by_contra! Q
    exact stop (relative_first_between ((rel1_le rel_at).trans (lt_add_one (b+1)).le)
      (Order.add_one_le_of_lt Q) yh)
  exact ⟨M,H,RnKappaIndex.wall_of_isLh (DotAnswerCoreWall.rel1_laws p) M H⟩

#print axioms relative_first_cycle_limit_exact_lh
end LogicUnity.CrossRepo.DotWilkenHeight
