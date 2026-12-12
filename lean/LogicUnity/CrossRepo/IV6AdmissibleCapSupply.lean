import LogicUnity.CrossRepo.IV6OrderedLocalCapSupply

/-! At a fixed finite comparison, a local cap extension is needed
only after histories that have already passed their own brackets.
There is no need for infinitely many choices for the next atom;
one ordered continuation suffices for each admissible history. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
universe u
private abbrev O := Ordinal.{0}
variable {R : Rows}

def OrderedHistoryValid {I : Type u} [LinearOrder I]
    (B : O) (P : ∀ i : I, ({j : I // j < i}→O) → O → Prop)
    (i : I) (prev : {j : I // j < i}→O) : Prop :=
  StrictMono prev ∧ (∀ j,prev j < B) ∧
    ∀ j, P j.val (fun k=>prev ⟨k.val,k.property.trans j.property⟩) (prev j)

theorem ordered_assignment_of_valid_extension {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (B : O) (P : ∀ i : I, ({j : I // j < i}→O) → O → Prop)
    (extension : ∀ i prev, OrderedHistoryValid B P i prev →
      ∃ y < B,(∀ j,prev j<y) ∧ P i prev y) :
    ∃ D : I→O, StrictMono D ∧ (∀ i,D i < B) ∧ ∀ i,P i (fun j=>D j.val) (D i) := by
  classical
  let make (i : I) (prev : {j : I // j < i}→O) : O :=
    if h : OrderedHistoryValid B P i prev then (extension i prev h).choose else 0
  let F : I→O := wellFounded_lt.fix (fun i prev=>make i (fun j=>prev j.val j.property))
  have invariant (i : I) :
      F i<B ∧ (∀ j < i,F j < F i) ∧ P i (fun j=>F j.val) (F i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let prev : {j : I // j < i}→O := fun j=>F j.val
      have h : OrderedHistoryValid B P i prev := by
        refine ⟨?_,fun j=>(ih j.val j.property).1,?_⟩
        · intro j k jk
          exact (ih k.val k.property).2.1 j.val jk
        · intro j
          exact (ih j.val j.property).2.2
      have eq : F i=make i prev := by
        dsimp only [F,prev]
        rw [WellFounded.fix_eq]
      have D : F i=(extension i prev h).choose := by rw [eq,show make i prev=_ from dif_pos h]
      have E := (extension i prev h).choose_spec
      rw [D]
      exact ⟨E.1,fun j ji=>E.2.1 ⟨j,ji⟩,E.2.2⟩
  exact ⟨F,fun _ j ij=>(invariant j).2.1 _ ij,fun i=>(invariant i).1,fun i=>(invariant i).2.2⟩

def AdmissibleLocalEpsilonSupply (hR : presents (·≤1) true R) (a d : O) (F : Finset O) : Prop :=
  let B := nextEpsLevel hR d 1
  let P (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) :=
    d < y ∧ (ω:O)^y=y ∧ localTrialBrackets hR a d F i prev y
  ∀ i prev, OrderedHistoryValid B P i prev → ∃ y < B,(∀ j,prev j<y) ∧ P i prev y

theorem selected_local_epsilon_brackets_of_admissible_supply (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (ed : (ω:O)^d=d)
    (hF : ∀ x∈F,x < nextEpsLevel hR a 1)
    (old : ∀ i∈selectedEpsilonSupport a F,i.val<a → i.val<d)
    (supply : AdmissibleLocalEpsilonSupply hR a d F) :
    ∃ move, SelectedLocalEpsilonBrackets hR a d F move := by
  let P (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) :=
    d < y ∧ (ω:O)^y=y ∧ localTrialBrackets hR a d F i prev y
  obtain ⟨D,Dm,Db,Dp⟩ := ordered_assignment_of_valid_extension (nextEpsLevel hR d 1) P supply
  exact selected_local_epsilon_brackets_of_assignment hR ed hF old D Dm Db Dp

theorem level_two_closed_at_of_admissible_local_supply (hR : presents (·≤1) true R)
    {a : O} (hn : a∈level R 1)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 2)
    (supply : ∀ F : Finset O, a∈F → (∀ x∈F,x<nextEpsLevel hR a 1) → ∀ p<a,
      ∃ d, p<d ∧ d<a ∧ d∈level R 2 ∧ AdmissibleLocalEpsilonSupply hR a d F) :
    a∈level R 2 := by
  apply level_two_closed_at_of_local_selected hR hn cof
  intro F aF FF p pa
  let E := (selectedEpsilonSupport a F).filter (fun z=>z.val<a)
  let b : O := E.sup Subtype.val
  have ba : b<a := (Finset.sup_lt_iff (epsilon_pos (level_epsilon 1 hn))).mpr
    (fun z hz=>(Finset.mem_filter.mp hz).2)
  obtain ⟨d,pd,da,dl,S⟩ := supply F aF FF (max p b) (max_lt pa ba)
  have old (i : EpsilonAtom) (ie : i∈selectedEpsilonSupport a F) (ia : i.val<a) : i.val<d :=
    (Finset.le_sup (f:=Subtype.val) (Finset.mem_filter.mpr ⟨ie,ia⟩)).trans_lt
      ((le_max_right _ _).trans_lt pd)
  obtain ⟨f,br⟩ := selected_local_epsilon_brackets_of_admissible_supply hR (level_epsilon 2 dl) FF old S
  exact ⟨d,(le_max_left _ _).trans_lt pd,da,dl,f,br⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.ordered_assignment_of_valid_extension
#print axioms LogicUnity.CrossRepo.level_two_closed_at_of_admissible_local_supply
