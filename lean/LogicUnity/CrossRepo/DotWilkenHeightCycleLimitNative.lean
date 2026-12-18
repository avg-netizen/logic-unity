import LogicUnity.CrossRepo.DotWilkenHeightRestartIndex

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1 rel1_le)
open RnKappaIndex (IsLh Min1)
open RnCarlsonRecurrence RnCarlsonRow2Recurrence RnKappaRecursion

private theorem limit_first_cycle_cut {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (le : (ω:O)^(α*ω)≤muVal R α) :
    limitPowerCut R α (α*ω)=α*(α*ω) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have l : Order.IsSuccLimit (α*ω) := by
    rw [show α*ω=(ω:O)^(α+1) by rw [Ordinal.opow_add_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one α))
  let f := fun γ : Set.Iio (α*ω) => powerWidthIdx R α γ.val
  have E (γ : Set.Iio (α*ω)) : f γ=γ.val+1 :=
    (mul_left_cancel₀ p.ne') (powerCap_first_cycles hR aa ep γ.2
      (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono γ.2).trans_le le))
  unfold limitPowerCut
  congr 1
  change (⨆ γ,f γ)=α*ω
  refine le_antisymm (Ordinal.iSup_le fun γ=>(E γ).trans_le (l.add_one_lt γ.2).le) ?_
  apply le_of_forall_lt
  intro x h
  exact ((lt_add_one x).trans_eq (E ⟨x,h⟩).symm).trans_le (Ordinal.le_iSup f ⟨x,h⟩)

theorem powerCap_cycle_limit_exact {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : (ω:O)^(α*ω)<muVal R α) :
    powerCap R α (α*ω)=α*(α*ω+2) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have l : Order.IsSuccLimit (α*ω) := by
    rw [show α*ω=(ω:O)^(α+1) by rw [Ordinal.opow_add_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one α))
  have Cut := limit_first_cycle_cut hR aa ep nt.le
  obtain ⟨M,H,_⟩ := relative_first_cycle_limit_exact_lh ep
  simp only [relative_first_cycle_limit_ordinal ep] at M H
  have root : relRoot α (α*(α*ω))=α*(α*ω) := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun h=>M _ h (relRoot_reaches _ _))
  obtain ⟨e,_,U,_,_,N⟩ := native_power_limit_cap hR aa ep l nt
  rw [Cut,root] at U
  have E : e=α*(α*ω)+α+1 := (H.2 U.1).antisymm (U.2 H.1)
  have B : e=α*(α*ω+1)+1 := by rw [E,mul_add_one]
  have no : ¬∃ j,e=α*(j+1) := by
    rintro ⟨j,J⟩
    exact no_grid_between_successive p
      (show α*(α*ω+1)<e by rw [B]; exact lt_add_one _)
      (show e<α*(α*ω+1)+α by rw [B]; exact (add_lt_add_iff_left _).2 a1)
      (J ▸ dvd_mul_right _ _)
  rw [N no,B,add_assoc,ai.2 1 a1,←mul_add_one,add_assoc,one_add_one_eq_two]

theorem terminalCap_cycle_limit_exact_bounds {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aa : α<A) (ep : (ω:O)^α=α) (term : (ω:O)^(α*ω)=muVal R α) :
    α*(α*ω+1)+1≤terminalCap R α (α*ω) ∧
      terminalCap R α (α*ω)<α*(α*ω+2) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have l : Order.IsSuccLimit (α*ω) := by
    rw [show α*ω=(ω:O)^(α+1) by rw [Ordinal.opow_add_one,ep]]
    exact isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one α))
  have Cut := limit_first_cycle_cut hR aa ep term.le
  obtain ⟨M,H,_⟩ := relative_first_cycle_limit_exact_lh ep
  simp only [relative_first_cycle_limit_ordinal ep] at M H
  obtain ⟨e,U,_,lo,hi⟩ := terminal_finite_tail_cut_bounds hR aa ep l 0 (by simpa using term)
  rw [Cut] at U
  have E : e=α*(α*ω)+α+1 := (H.2 U.1).antisymm (U.2 H.1)
  have B : e=α*(α*ω+1)+1 := by rw [E,mul_add_one]
  refine ⟨?_,?_⟩
  · simpa only [Nat.cast_zero,mul_zero,zero_add,add_zero,B] using lo
  · simpa only [Nat.cast_zero,mul_zero,zero_add,add_zero,B,mul_one,add_assoc,ai.2 1 a1,
      ←mul_add_one,one_add_one_eq_two] using hi

#print axioms powerCap_cycle_limit_exact
#print axioms terminalCap_cycle_limit_exact_bounds
end LogicUnity.CrossRepo.DotWilkenHeight
