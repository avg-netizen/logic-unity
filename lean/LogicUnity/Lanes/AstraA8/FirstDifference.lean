import LogicUnity.Lanes.AstraA8.Stationary

/-! The budget at the first difference, even for ranked endpoints.
A Below path can never restore an earlier changed position. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

open RawBoundaryCore RawBoundaryCompletion RawProtectedBoundary RawRelativeClosure

def FirstDrop (P Q : Pat) (j : ℕ) :=
  j<P.length ∧ j<Q.length ∧ P.take j=Q.take j ∧
    Less (atBudget Q j) (atBudget P j)

def BudgetOrder (P Q : Pat) := Q<+:P ∨ ∃ j, FirstDrop P Q j

theorem budget_take (a : j<P.length) :
    atBudget (P.take (j+1)) j=atBudget P j :=
  atBudget_prefix (List.take_prefix ..) (by rw [List.length_take];omega)

theorem FirstDrop.ne (d : FirstDrop P Q j) : P.take (j+1)≠Q.take (j+1) := by
  intro e
  have lt := d.2.2.2
  rw [←budget_take d.1,←budget_take d.2.1,e] at lt
  exact less_wf.irrefl.irrefl _ lt

theorem FirstDrop.left (d : FirstDrop P Q j) (e : W.take (j+1)=P.take (j+1)) :
    FirstDrop W Q j := by
  have a := d.1
  have b : j<W.length := by
    have t := congrArg List.length e
    rw [List.length_take,List.length_take] at t
    omega
  refine ⟨b,d.2.1,?_,?_⟩
  · have eq := congrArg (List.take j) e
    simp only [List.take_take,min_eq_left (Nat.le_succ j)] at eq
    exact eq.trans d.2.2.1
  rw [←budget_take b,e,budget_take a]
  exact d.2.2.2

theorem FirstDrop.right (d : FirstDrop P Q j) (e : W.take (j+1)=Q.take (j+1)) :
    FirstDrop P W j := by
  have a := d.2.1
  have b : j<W.length := by
    have t := congrArg List.length e
    rw [List.length_take,List.length_take] at t
    omega
  refine ⟨d.1,b,?_,?_⟩
  · have eq := congrArg (List.take j) e
    simp only [List.take_take,min_eq_left (Nat.le_succ j)] at eq
    exact d.2.2.1.trans eq.symm
  rw [←budget_take b,e,budget_take a]
  exact d.2.2.2

theorem take_short (e : P.take i=Q.take i) (le : j ≤ i) : P.take j=Q.take j := by
  simpa only [List.take_take,min_eq_left le] using congrArg (List.take j) e

theorem take_keep (p : Q<+:P) (le : j≤Q.length) : P.take j=Q.take j := by
  obtain ⟨B,rfl⟩ := p
  exact List.take_append_of_le_length le

theorem BudgetOrder.trans (a : BudgetOrder P W) (b : BudgetOrder W Q) : BudgetOrder P Q := by
  rcases a with p|⟨i,d⟩ <;> rcases b with k|⟨j,g⟩
  · exact .inl (k.trans p)
  · exact .inr ⟨j,g.left (take_keep p g.1)⟩
  · rcases lt_or_ge i Q.length with lt|le
    · exact .inr ⟨i,d.right (take_keep k lt).symm⟩
    left
    have eq := take_short d.2.2.1 le
    rw [take_keep k le_rfl,List.take_length] at eq
    rw [←eq]
    exact List.take_prefix ..
  right
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact ⟨i,d.right (take_short g.2.2.1.symm lt)⟩
  · exact ⟨i,d.1,g.2.1,d.2.2.1.trans g.2.2.1,g.2.2.2.trans d.2.2.2⟩
  exact ⟨j,g.left (take_short d.2.2.1 lt)⟩

theorem budget_order_step (s : Six P) (go : StepR rawStep Q P) : BudgetOrder P Q := by
  have keep := stable_step_prefix s.1 (clean_stable s.1 s.2.1) go
  have old := List.dropLast_prefix P
  rcases lt_or_ge P.dropLast.length Q.length with lt|le
  · have b := s.1.base_len
    have len := List.length_dropLast (xs:=P)
    have eq := (take_keep old le_rfl).trans (take_keep keep le_rfl).symm
    exact .inr ⟨_,by omega,lt,eq,(boundary_budget s.1 (by omega) lt eq go).2 (by omega)⟩
  exact .inl (by rw [←keep.eq_of_length_le le];exact old)

theorem Below.budgets (s : Six P) (d : Below P Q) : BudgetOrder P Q := by
  induction d with
  | self => exact .inl (List.prefix_refl _)
  | pre _ p _ ih => exact ih.trans (.inl p)
  | step d g ih => exact ih.trans (budget_order_step (Below.six s d) g)

theorem Growth.below (e : Growth y x) : Below x.output y.output := by
  have h := e.1
  clear e
  induction h with
  | single d => exact d.below
  | tail _ d ih => exact Below.chain d.below ih

theorem Spaced.first (e : Spaced y x) :
    ∃ j, x.op.K.length≤j ∧ FirstDrop x.output y.op.K j ∧
      ∀ Z, y.op.K<+:Z → FirstDrop x.output Z j := by
  have d := Below.pre e.1.1.below (show y.op.K<+:y.output from List.prefix_append ..)
    y.test.right
  rcases Below.budgets x.six d with pre|⟨j,h⟩
  · exact (e.2.2.1.not_ge pre.length_le).elim
  have l : x.op.K.length≤j := by
    by_contra! lt
    have p : x.op.K<+:x.output := List.prefix_append ..
    exact h.ne ((take_keep p lt).trans (take_keep e.1.1.2.2.2.1 lt).symm)
  exact ⟨j,l,h,fun _ p=>h.right (take_keep p h.2.1)⟩

theorem Stationary.direct (e : Stationary y x) (endRow : x.arg=B++[t]) :
    Insert (x.op.K.length+1) x.output (y.op.K.length-x.op.K.length) (y.op.out x.arg) ∧
    (∃ j, x.op.K.length≤j ∧ FirstDrop x.output y.op.K j ∧
      FirstDrop x.output (y.op.out x.arg) j) ∧
    ¬Failure (y.op.out B) (mapRow y.op.f t) := by
  obtain ⟨j,l,d,keep⟩ := e.1.first
  refine ⟨e.insert,⟨j,l,d,keep _ (List.prefix_append ..)⟩,?_⟩
  intro f
  have p : y.op.out B++[mapRow y.op.f t]<+:y.output := by
    obtain ⟨D,eq⟩ := e.1.1.2.2.2.2
    exact ⟨D.map (mapRow y.op.f),by simp [Checked.output,Op.out,←eq,endRow]⟩
  exact f.fail (acc_pre y.test.target y.test.pure e.paid f.six.1.starts p)

#print axioms budget_take
#print axioms FirstDrop.ne
#print axioms FirstDrop.left
#print axioms FirstDrop.right
#print axioms take_short
#print axioms take_keep
#print axioms BudgetOrder.trans
#print axioms budget_order_step
#print axioms Below.budgets
#print axioms Growth.below
#print axioms Spaced.first
#print axioms Stationary.direct
end LogicUnity.Lanes.AstraA8.Transform
