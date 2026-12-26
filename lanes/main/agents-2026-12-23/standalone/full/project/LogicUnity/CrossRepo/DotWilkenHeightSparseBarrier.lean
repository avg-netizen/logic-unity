-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightSparseBarrier; 88 of 238 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightTerminalRank

/-! # DotWilkenHeightSparseBarrier

3 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`terminal_finite_tail_cut_bounds`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (IsLh Min1)

open Alexander313.Carlson (coreBound)

open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two omega_lt_canonicalAnswer_two)

theorem cap_finite_tail {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ) (h : (ω:O)^(ζ+(n:O))<muVal rows α) :
    powerCap rows α (ζ+(n:O))=powerCap rows α ζ+α*(n:O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,←add_assoc] at h ⊢
    have ht := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one (ζ+(n:O)))).trans h
    rw [powerCap_succ hR aa ep h,ih ht,mul_add_one,add_assoc]

private theorem terminal_limit_cut_bounds {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit ζ) (term : (ω:O)^ζ=muVal rows α) :
    let c := limitPowerCut rows α ζ
    ∃ e, IsLh (rel1 α) c e ∧ (∀ z≤e, ¬rel1 α z (e+1)) ∧
      e≤terminalCap rows α ζ ∧ terminalCap rows α ζ<e+α := by
  let c := limitPowerCut rows α ζ
  let q := (ω:O)^ζ
  let v := nuVal rows α q
  let l := liftChart rows α v
  let b := terminalCap rows α ζ
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have cut : 0<c ∧ α∣c ∧ l c∈blockJBar rows α q ∧
      ∀ γ<ζ, v+nuWidth rows α ((ω:O)^γ)≤l c :=
    power_limit_grid_cut_exact hR aa ep (pos_iff_ne_zero.2 lim.ne_bot) term.le
  obtain ⟨e,ce,R,W,eb,Lo,up⟩ := terminal_power_component_cell_at hR aa ep term cut.1 cut.2.2.1 cut.2.2.2
  have ⟨_,_,M⟩ := limitPowerCut_roots_cofinal hR aa ep lim term.le
  have root : relRoot α c=c := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
  change IsLh (rel1 α) (relRoot α c) e at R
  rw [root] at R
  refine ⟨e,R,W,eb,?_⟩
  have vL := (nuVal_mem_nuSet hR a1 aa ai term.le).1.2
  have G : e+α=α*(e/α+1) := by
    calc
      e+α = (α*(e/α)+e%α)+α := congrArg (·+α) (div_add_mod e α).symm
      _ = α*(e/α)+α := by
        rw [add_assoc]
        congr 1
        have mm := Ordinal.mod_lt e a0.ne'
        rw [←ep] at mm ⊢
        exact (Ordinal.isPrincipal_add_omega0_opow α).add_eq_right mm
      _ = _ := (mul_add_one _ _).symm
  by_contra! bad
  have K := (chart_adjunction hR aa ep vL).2 bad
  change liftChart rows α v (e+α)≤lhVal α at K
  rw [G,←add_zero (α*(e/α+1)),lift_mul_add a0,kappaVal_zero hR,add_zero] at K
  exact up.not_ge K

theorem terminal_finite_tail_cut_bounds {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α)
    (lim : Order.IsSuccLimit ζ) (n : ℕ) (term : (ω:O)^(ζ+(n:O))=muVal rows α) :
    let c := limitPowerCut rows α ζ
    ∃ e, IsLh (rel1 α) c e ∧ (∀ z≤e, ¬rel1 α z (e+1)) ∧
      e≤terminalCap rows α (ζ+(n:O)) ∧ terminalCap rows α (ζ+(n:O))<e+α*((n:O)+1) := by
  let c := limitPowerCut rows α ζ
  cases n with
  | zero => simpa using terminal_limit_cut_bounds hR aa ep lim (by simpa using term)
  | succ n =>
    simp only [Nat.cast_succ,←add_assoc] at term ⊢
    have eN : ζ≤ζ+(n:O) := le_self_add
    have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
      (lt_add_one (ζ+(n:O)))).trans_eq term
    have znt := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone eN).trans_lt nt
    obtain ⟨e,ce,R,W,inG,outG⟩ := native_power_limit_cap hR aa ep lim znt
    have ⟨_,_,M⟩ := limitPowerCut_roots_cofinal hR aa ep lim znt.le
    have root : relRoot α c=c := by
      apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
    change IsLh (rel1 α) (relRoot α c) e at R
    rw [root] at R
    have ⟨d,da,D⟩ := terminal_succ_cap hR aa ep term
    rw [cap_finite_tail hR aa ep n nt] at D
    have GG : e≤powerCap rows α ζ ∧ powerCap rows α ζ≤e+α := by
      by_cases g:∃ j,e=α*(j+1)
      · rw [inG g]; exact ⟨le_rfl,le_self_add⟩
      · rw [outG g]; exact ⟨le_self_add,le_rfl⟩
    refine ⟨e,R,W,?_,?_⟩
    · rw [D]; exact GG.1.trans (le_self_add.trans le_self_add)
    · rw [D]
      calc
        powerCap rows α ζ+α*(n:O)+d ≤ e+α+α*(n:O)+d := add_le_add_left (add_le_add_left GG.2 _) _
        _ < e+α+α*(n:O)+α := (add_lt_add_iff_left _).2 da
        _ = e+α*((n:O)+1+1) := by
          have fin : 1+(n:O)=(n:O)+1 := by rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm 1 n]
          calc
            _ = e+(α*(1+(n:O))+α) := by rw [mul_add,mul_one]; simp only [add_assoc]
            _ = _ := by simp only [fin,mul_add_one]

end LogicUnity.CrossRepo.DotWilkenHeight
