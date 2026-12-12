import Mathlib.SetTheory.Ordinal.Principal

/-! An abstract budget for a stack of active warm words and
pending header recalls. The ordinal is a termination device;
it is never added to the literal raw rank. -/
namespace LogicUnity.CrossRepo.WideHeaderStackBudget

open Ordinal Order

inductive Job
  | active (width : ℕ)
  | pending (width copies : ℕ)

noncomputable def activeCost (q : ℕ) : Ordinal.{0} := ω^((2*q+1 : ℕ) : Ordinal.{0})
noncomputable def recallCost (q t : ℕ) : Ordinal.{0} := ω^((2*(q+1) : ℕ) : Ordinal.{0})*t+1

noncomputable def Job.cost : Job→Ordinal.{0}
  | .active q => activeCost q
  | .pending q t => recallCost q t

/-- Put the newest job at the right end of the ordinal sum. -/
noncomputable def stack : List Job→Ordinal.{0}
  | [] => 0
  | J::Js => stack Js+J.cost

private theorem omega_exp_nat_lt {i j : ℕ} (h : i<j) :
    (ω:Ordinal.{0})^(i:Ordinal.{0})<ω^(j:Ordinal.{0}) :=
  (opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast h)

theorem active_positive (q : ℕ) : 0<activeCost q := opow_pos _ omega0_pos

theorem recall_spent (q : ℕ) : recallCost q 0=1 := by simp [recallCost]

theorem launch (q t : ℕ) : recallCost q t+activeCost q<activeCost (q+1) := by
  let A : Ordinal.{0} := ω^((2*(q+1) : ℕ) : Ordinal.{0})
  let E : Ordinal.{0} := (2*(q+1)+1 : ℕ)
  have a : A<ω^E := by
    have e : (2*(q+1) : ℕ)<2*(q+1)+1 := by omega
    exact omega_exp_nat_lt e
  have b : activeCost q<ω^E := by
    have e : (2*q+1 : ℕ)<2*(q+1)+1 := by omega
    exact omega_exp_nat_lt e
  have big : (1:Ordinal.{0})<ω^E := by
    have e := omega_exp_nat_lt (show (0:ℕ)<2*(q+1)+1 by omega)
    simpa only [Nat.cast_zero,opow_zero] using e
  have finite : A*(t:Ordinal.{0})<ω^E := by
    have form : A*ω=ω^E := by
      dsimp [A,E]
      conv_lhs => arg 2; rw [←opow_one (ω:Ordinal.{0})]
      rw [←opow_add,Nat.cast_add,Nat.cast_one]
    calc
      A*(t:Ordinal.{0}) < A*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 t) (opow_pos _ omega0_pos)
      _ = ω^E := form
  change A*(t:Ordinal.{0})+1+activeCost q<ω^E
  exact isPrincipal_add_omega0_opow _ (isPrincipal_add_omega0_opow _ finite big) b

theorem resume (q t : ℕ) : recallCost q t+activeCost q<recallCost q (t+1) := by
  let A : Ordinal.{0} := ω^((2*(q+1) : ℕ) : Ordinal.{0})
  have small : activeCost q<A := by
    exact omega_exp_nat_lt (by omega : 2*q+1<2*(q+1))
  have one : (1:Ordinal.{0})<A := by
    have e := omega_exp_nat_lt (show (0:ℕ)<2*(q+1) by omega)
    simpa only [Nat.cast_zero,opow_zero] using e
  have within : 1+activeCost q<A := isPrincipal_add_omega0_opow _ one small
  change A*(t:Ordinal.{0})+1+activeCost q<A*((t+1:ℕ):Ordinal.{0})+1
  rw [add_assoc,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact (add_lt_add_right within _).trans (by simp)

inductive Step : List Job→List Job→Prop
  | branch (q t : ℕ) (tail : List Job) :
      Step (.active q::.pending q t::tail) (.active (q+1)::tail)
  | recall (q t : ℕ) (tail : List Job) :
      Step (.active q::.pending q t::tail) (.pending q (t+1)::tail)
  | atom (tail : List Job) : Step tail (.active 0::tail)
  | exhausted (q : ℕ) (tail : List Job) : Step tail (.pending q 0::tail)

theorem Step.descends {A B : List Job} (h : Step A B) : stack A<stack B := by
  cases h with
  | branch q t tail =>
    change stack tail+recallCost q t+activeCost q<stack tail+activeCost (q+1)
    rw [add_assoc]
    exact add_lt_add_right (launch q t) _
  | recall q t tail =>
    change stack tail+recallCost q t+activeCost q<stack tail+recallCost q (t+1)
    rw [add_assoc]
    exact add_lt_add_right (resume q t) _
  | atom =>
    simp only [stack,Job.cost]
    simpa only [add_zero] using add_lt_add_right (active_positive 0) _
  | exhausted q => simp [stack,Job.cost,recall_spent]

theorem stack_wf : WellFounded Step := Subrelation.wf Step.descends (InvImage.wf stack Ordinal.lt_wf)

end LogicUnity.CrossRepo.WideHeaderStackBudget

#print axioms LogicUnity.CrossRepo.WideHeaderStackBudget.stack_wf
