import LogicUnity.CrossRepo.DotWilkenHeightAtBase

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon)
open RnKappaIndex (IsLh Min1 Wall)

theorem low_grid_is_minimum {α η : O} (ep : (ω:O)^α=α) (ha : η≤α) :
    Min1 (rel1 α) (α*η) := by
  rcases eq_zero_or_pos η with rfl|p
  · rw [mul_zero]
    exact relativeMin_zero _
  · rcases ha.lt_or_eq with lt|rfl
    · obtain ⟨_,_,_,M⟩ := relative_cell_classifier_eps ep lt p
      exact M
    · have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
        (zero_lt_one.trans (admissible_epsilon ep).1)
      have G := (relative_first_crossing_cell lim).1
      simpa only [ep] using G

/-- Actual relative minimum enumeration at every grid up to α².
The missing nonminimal residues in each cell do not change its
ordinal width α as an enumeration interval. -/
theorem low_grid_exact_relative_index {α η : O} (ep : (ω:O)^α=α) (ha : η≤α) :
    relativeIndex α (α*η)=Ordinal.lift.{1} (α*η) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  induction η using Ordinal.limitRecOn with
  | zero =>
    rw [mul_zero,Ordinal.lift_zero]
    exact le_antisymm (by simpa only [Ordinal.lift_zero] using relativeIndex_le_lift α 0) zero_le
  | add_one n ih =>
    rcases eq_zero_or_pos n with rfl|p
    · rw [zero_add,mul_one]
      exact (relativeIndex_initial_cell a0).1
    have nα := (lt_add_one n).trans_le ha
    obtain ⟨r,rα,R,M⟩ := relative_cell_classifier_eps ep nα p
    have W := RnKappaIndex.wall_of_isLh (DotAnswerCoreWall.rel1_laws a0) M R
    obtain ⟨I,_⟩ := relativeIndex_after_wall ai M R (fun z le=>W z le _ (lt_add_one _)) a0 le_rfl
    have P : IsPrincipal (·+·) α := ep ▸ Ordinal.isPrincipal_add_omega0_opow α
    rw [add_assoc,P.add_eq_right rα,←mul_add_one,ih nα.le,←Ordinal.lift_add,←mul_add_one] at I
    exact I
  | limit n lim ih =>
    let f := fun i : Set.Iio n => α*i.val
    have up (i : Set.Iio n) : f i≤α*n := mul_le_mul_right i.2.le α
    have N : n=⨆ i : Set.Iio n,i.val := by
      apply le_antisymm _ (Ordinal.iSup_le fun i=>i.2.le)
      apply le_of_forall_lt
      intro z zn
      exact (lt_add_one z).trans_le (Ordinal.le_iSup _ (⟨z+1,lim.add_one_lt zn⟩ : Set.Iio n))
    have S : α*n=⨆ i,f i := (congrArg (α*·) N).trans (Ordinal.mul_iSup _ _)
    have cof : ∀ z<α*n, ∃ i,z<f i := fun z h=>Ordinal.lt_iSup_iff.1 (h.trans_eq S)
    rw [relativeIndex_cofinal f up cof]
    refine le_antisymm (Ordinal.iSup_le fun i=>(ih i.1 i.2 (i.2.le.trans ha)).trans_le (Ordinal.lift_le.2 (up i))) ?_
    apply le_of_forall_lt
    intro w wn
    obtain ⟨x,xn,rfl⟩ := Ordinal.lt_lift_iff.1 wn
    obtain ⟨i,xi⟩ := cof x xn
    have B : BddAbove (Set.range fun i=>relativeIndex α (f i)) :=
      ⟨Ordinal.lift.{1} (α*n),by
        rintro _ ⟨j,rfl⟩
        exact (ih j.1 j.2 (j.2.le.trans ha)).trans_le (Ordinal.lift_le.2 (up j))⟩
    exact ((Ordinal.lift_lt.2 xi).trans_eq (ih i.1 i.2 (i.2.le.trans ha)).symm).trans_le (le_ciSup B i)

#print axioms low_grid_exact_relative_index
end LogicUnity.CrossRepo.DotWilkenHeight
