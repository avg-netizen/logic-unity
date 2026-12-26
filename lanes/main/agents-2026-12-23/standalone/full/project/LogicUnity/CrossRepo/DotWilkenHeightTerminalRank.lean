-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightTerminalRank; 151 of 170 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightLimitRank

/-! # DotWilkenHeightTerminalRank

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`terminalCap`, `terminal_succ_cap`, `terminal_rank_window`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1)

noncomputable def terminalCap (rows : Rows) (α η : O) : O :=
  lowerChart rows α (nuVal rows α ((ω:O)^η)) (lhVal α)

theorem terminal_limit_rank {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit η) (h : (ω:O)^η=muVal rows α) :
    ∃ d<α, relativeIndex α (relRoot α (terminalCap rows α η))=Ordinal.lift.{1} (α*η+d) := by
  let c := limitPowerCut rows α η
  let b := terminalCap rows α η
  let q := (ω:O)^η
  let v := nuVal rows α q
  let k := kappaVal rows α
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have cut : 0<c ∧ α∣c ∧ l c∈blockJBar rows α q ∧
      ∀ γ<η, v+nuWidth rows α ((ω:O)^γ)≤l c :=
    power_limit_grid_cut_exact hR aa ep (pos_iff_ne_zero.2 lim.ne_bot) h.le
  obtain ⟨e,ce,R,W,eb,Lo,up⟩ := terminal_power_component_cell_at hR aa ep h cut.1 cut.2.2.1 cut.2.2.2
  change e≤b at eb
  have iC := limitPowerCut_index hR aa ep lim h.le fun γ g =>
    native_power_root_sandwich hR aa ep
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans_eq h)
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aa ep lim h.le
  have rc : relRoot α c=c := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>C _ lt (relRoot_reaches _ _))
  change IsLh (rel1 α) (relRoot α c) e at R
  rw [rc] at R
  rcases eb.lt_or_eq with lt|eq
  · have vL := (nuVal_mem_nuSet hR a1 aa ai h.le).1.2
    have eNext : e+α=α*(e/α+1) := by
      calc
        e+α = (α*(e/α)+e%α)+α := congrArg (·+α) (div_add_mod e α).symm
        _ = α*(e/α)+α := by
          rw [add_assoc]
          congr 1
          have mm := Ordinal.mod_lt e a0.ne'
          rw [←ep] at mm ⊢
          exact (Ordinal.isPrincipal_add_omega0_opow α).add_eq_right mm
        _ = _ := (mul_add_one _ _).symm
    have upp : b<e+α := by
      by_contra! bad
      have z := (chart_adjunction hR aa ep vL).2 bad
      change l (e+α)≤lhVal α at z
      rw [eNext] at z
      change liftChart rows α v (α*(e/α+1))≤_ at z
      rw [←add_zero (α*(e/α+1)),lift_mul_add a0,kappaVal_zero hR,add_zero] at z
      exact up.not_ge z
    let d := b-e
    have ed : e+d=b := Ordinal.add_sub_cancel_of_le eb
    have d0 : 0<d := pos_iff_ne_zero.2 fun z=> by
      rw [z,add_zero] at ed
      exact lt.ne ed
    have da : d<α := (add_lt_add_iff_left e).1 (ed.trans_lt upp)
    obtain ⟨J,M⟩ := relativeIndex_after_wall ai C R W d0 da.le
    rw [ed] at J M
    have rb : relRoot α b=b := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
    refine ⟨d,da,?_⟩
    change relativeIndex α (relRoot α b)=_
    rw [rb,J,iC,Ordinal.lift_add]
  · refine ⟨0,a0,?_⟩
    change relativeIndex α (relRoot α b)=_
    rw [←eq,←relRoot_eq_of_first a0 R.1,rc,iC,add_zero]

theorem terminal_succ_cap {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (h : (ω:O)^(η+1)=muVal rows α) :
    ∃ d<α, terminalCap rows α (η+1)=powerCap rows α η+d := by
  let q := (ω:O)^(η+1)
  let v := nuVal rows α q
  let k := kappaVal rows α
  let b := terminalCap rows α (η+1)
  let e := powerCap rows α η
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)).trans_eq h
  have vL := (nuVal_mem_nuSet hR a1 aa ai h.le).1.2
  have E : l e=v+nuWidth rows α ((ω:O)^η) := by
    unfold l e powerCap
    rw [←add_zero (α*powerWidthIdx rows α η),lift_mul_add a0,kappaVal_zero hR,add_zero,
      powerWidthIdx_mul hR aa ep nt]
  have N : l (e+α)=v+nuWidth rows α ((ω:O)^η)+k := by
    unfold l e powerCap
    rw [←mul_add_one,←add_zero (α*(powerWidthIdx rows α η+1)),lift_mul_add a0,kappaVal_zero hR,add_zero,
      mul_add_one,powerWidthIdx_mul hR aa ep nt,add_assoc]
  obtain ⟨r,rk,R⟩ := successor_power_terminal_residue hR aa ep h
  have be : e≤b := (chart_adjunction hR aa ep vL).1 (E.trans_le (R.symm ▸ le_self_add))
  have en : b<e+α := by
    by_contra! B
    have Z := (chart_adjunction hR aa ep vL).2 B
    change l (e+α)≤lhVal α at Z
    rw [N,R] at Z
    exact ((add_lt_add_iff_left _).2 rk).not_ge Z
  let d := b-e
  have ed : e+d=b := Ordinal.add_sub_cancel_of_le be
  exact ⟨d,(add_lt_add_iff_left e).1 (ed.trans_lt en),ed.symm⟩

theorem terminal_succ_rank {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α)
    (h : (ω:O)^(η+1)=muVal rows α) :
    ∃ d<α, relativeIndex α (relRoot α (terminalCap rows α (η+1))) =
      powerRootRank rows α η+Ordinal.lift.{1} d := by
  let e := powerCap rows α η
  let r := relRoot α e
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)).trans_eq h
  obtain ⟨d,da,D⟩ := terminal_succ_cap hR aa ep h
  refine ⟨d,da,?_⟩
  rw [D]
  by_cases dz:d=0
  · subst d
    rw [add_zero,Ordinal.lift_zero,add_zero]
    rfl
  · obtain ⟨M,E⟩ := nonterminal_relative_component_exact hR aa ep nt
      (powerCap_pos hR aa ep nt) (powerCap_image hR aa ep nt)
    obtain ⟨J,C⟩ := relativeIndex_after_wall ai M E (powerCap_closed hR aa ep nt) (pos_iff_ne_zero.2 dz) da.le
    have re : relRoot α (e+d)=e+d := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>C _ lt (relRoot_reaches _ _))
    change relativeIndex α (relRoot α (e+d))=_
    rw [re,J]
    rfl

/-- The terminal relative component index is in the indicated two-cell
window. At a limit exponent the window sharpens to one cell. -/
theorem terminal_rank_window {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^η=muVal rows α) :
    ∃ γ, γ≤η ∧ η≤γ+1 ∧
      Ordinal.lift.{1} (α*γ)≤relativeIndex α (relRoot α (terminalCap rows α η)) ∧
      relativeIndex α (relRoot α (terminalCap rows α η))<Ordinal.lift.{1} (α*(η+1)) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  induction η using Ordinal.limitRecOn with
  | zero =>
    exfalso
    exact Ordinal.one_lt_omega0.not_ge ((omega0_le_muVal hR aa ep).trans_eq (h.symm.trans (opow_zero _)))
  | add_one n _ =>
    obtain ⟨d,da,D⟩ := terminal_succ_rank hR aa ep h
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one n)).trans_eq h
    have ⟨lo,hi⟩ := native_power_root_sandwich hR aa ep nt
    refine ⟨n,(lt_add_one n).le,le_rfl,?_,?_⟩
    · exact lo.trans (D.symm ▸ le_self_add)
    · rw [D,mul_add_one,Ordinal.lift_add]
      exact (add_le_add_left hi _).trans_lt ((add_lt_add_iff_left _).2 (Ordinal.lift_lt.2 da))
  | limit n lim _ =>
    obtain ⟨d,da,D⟩ := terminal_limit_rank hR aa ep lim h
    refine ⟨n,le_rfl,(lt_add_one n).le,?_,?_⟩
    · rw [D,Ordinal.lift_add]
      exact le_self_add
    · rw [D,mul_add_one]
      exact Ordinal.lift_lt.2 ((add_lt_add_iff_left _).2 da)

end LogicUnity.CrossRepo.DotWilkenHeight
