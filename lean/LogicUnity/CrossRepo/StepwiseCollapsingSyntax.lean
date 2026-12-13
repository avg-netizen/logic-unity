import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic

/-! Uniform syntax for Wilken's stepwise collapsing
system with initial base 1. The comparator does
not call an ordinal oracle, and it is total by an
explicit natural-number descent. A cons node is an
additively principal collapsing term plus its tail
in additive normal form. -/

namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax
open Ordinal

inductive Code where
  | zero
  | cons (level : ℕ) (argument rest : Code)
  deriving DecidableEq, Repr

def Code.bulk : Code → ℕ
  | .zero => 1
  | .cons _ a b => a.bulk+b.bulk+1

theorem Code.bulk_pos (x : Code) : 0<x.bulk := by
  cases x <;> simp [Code.bulk]

abbrev Seen (x : Code) := {a : Code // a.bulk≤x.bulk}

def Code.visible (i : ℕ) : (x : Code) → List (Seen x)
  | .zero => []
  | .cons j a b =>
    let head : List (Seen (.cons j a b)) :=
      if j=i then [⟨.cons j a .zero,by have := b.bulk_pos; simp [Code.bulk];omega⟩]
      else if i<j then
        (a.visible i).map fun t=>⟨t.1,by have := t.2;change _≤a.bulk+b.bulk+1;omega⟩
      else []
    head++(b.visible i).map fun t=>⟨t.1,by have := t.2;change _≤a.bulk+b.bulk+1;omega⟩

def Code.cmp (x y : Code) : Ordering :=
  match x,y with
  | .zero,.zero => .eq
  | .zero,.cons .. => .lt
  | .cons ..,.zero => .gt
  | .cons i a r,.cons j b s =>
    match compare i j with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      let order := a.cmp b
      if order=.eq then r.cmp s
      else if
        (order=.lt ∧ (a.visible i).all (fun t=>t.1.cmp (.cons j b .zero)==.lt)=true) ∨
          (b.visible j).any (fun t=>(Code.cons i a .zero).cmp t.1 != .gt)=true
        then .lt else .gt
termination_by x.bulk+y.bulk
decreasing_by
  all_goals simp only [Code.bulk]
  all_goals
    have pa := Code.bulk_pos a
    have pb := Code.bulk_pos b
    have pr := Code.bulk_pos r
    have ps := Code.bulk_pos s
    first | (have := t.2;omega) | omega

def Code.theta (i : ℕ) (a : Code) : Code := .cons i a .zero

def Code.plus (x y : Code) : Code :=
  match x,y with
  | .zero,_ => y
  | _,.zero => x
  | .cons i a r,.cons j b _ =>
    if (Code.theta i a).cmp (Code.theta j b)=.lt then y else .cons i a (r.plus y)

def Code.belowBand (i : ℕ) : Code → Bool
  | .zero => true
  | .cons j _ _ => decide (j < i)

def Code.valid : Code → Bool
  | .zero => true
  | .cons i a r =>
    a.valid && r.valid && a.belowBand (i+2) &&
      match r with
      | .zero => true
      | .cons j b _ => (Code.theta i a).cmp (Code.theta j b) != .lt

def Code.tower (n : ℕ) : Code :=
  (List.range (n+1)).foldr Code.theta .zero

def longCode : Code := .theta 0 (.theta 1 (.theta 1 (.theta 1 .zero)))
def howardCode : Code := Code.tower 2

#print axioms Code.cmp
#print axioms Code.valid
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
