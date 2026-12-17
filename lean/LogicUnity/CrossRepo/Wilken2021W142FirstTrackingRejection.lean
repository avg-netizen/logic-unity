import LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension

namespace LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W140CountableGuardedStepClosure
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
noncomputable section

theorem dom_iff_row {g : Grid} {i j : ℕ} :
    (i,j)∈dom g ↔ ∃ r, g[i]?=some r ∧ j < r.length := by
  change (entryAt g i j).isSome=true ↔ _
  unfold entryAt
  cases R : g[i]? with
  | none => simp
  | some r =>
    by_cases H : j < r.length
    · simp [H]
    · simp [H]

theorem old_prefix_under_suffix (g h : Grid) {i : ℕ} (I : i < g.length) (j : ℕ) :
    ((i,j)∈dom (g++h) ↔ (i,j)∈dom g) ∧ indexPrefix (g++h) i j=indexPrefix g i j := by
  refine ⟨?_,?_⟩
  · simp [dom_iff_row,List.getElem?_append_left I]
  · simp [indexPrefix,List.take_append_of_le_length I.le,List.getElem?_append_left I]

theorem last_prefix (p : Grid) (r : List O) (j : ℕ) :
    indexPrefix (p++[r]) p.length j=p++[r.take (j+1)] := by simp [indexPrefix]

theorem last_dom (p : Grid) (r : List O) (j : ℕ) :
    (p.length,j)∈dom (p++[r]) ↔ j < r.length := by simp [dom_iff_row]

theorem prefix_kappa_cases (g : Grid) (x : O) {q : Grid} (P : ProperPrefix q (g++[[x]])) :
    q=g ∨ ProperPrefix q g := by
  obtain ⟨⟨i,j⟩,h,A,C⟩ := P
  by_cases l : i < g.length
  · obtain ⟨L,E⟩ := old_prefix_under_suffix g [[x]] l j
    rcases eq_or_ne q g with e | e
    · exact .inl e
    · exact .inr ⟨(i,j),L.1 h,A.trans E,e⟩
  · obtain ⟨r,R,_⟩ := dom_iff_row.1 h
    have I := (List.getElem?_eq_some_iff.1 R).choose
    have Eq : i=g.length := by simp at I; omega
    subst i
    have z : j=0 := by have h := (last_dom g [x] j).1 h; simp at h; omega
    subst j
    exact (C (by simpa [last_prefix] using A)).elim

theorem prefix_nu_cases (p : Grid) (r : List O) (x : O) {q : Grid}
    (P : ProperPrefix q (p++[r++[x]])) : q=p++[r] ∨ ProperPrefix q (p++[r]) := by
  obtain ⟨⟨i,j⟩,h,A,C⟩ := P
  by_cases l : i < p.length
  · have E := old_prefix_under_suffix p [r++[x]] l j
    have F := old_prefix_under_suffix p [r] l j
    rcases eq_or_ne q (p++[r]) with e | e
    · exact .inl e
    · exact .inr ⟨(i,j),F.1.2 (E.1.1 h),(A.trans E.2).trans F.2.symm,e⟩
  · obtain ⟨w,W,_⟩ := dom_iff_row.1 h
    have I := (List.getElem?_eq_some_iff.1 W).choose
    have Eq : i=p.length := by simp at I; omega
    subst i
    have L := (last_dom p (r++[x]) j).1 h
    simp only [List.length_append,List.length_singleton] at L
    by_cases lt : j < r.length
    · rw [last_prefix,List.take_append_of_le_length (by omega)] at A
      rcases eq_or_ne q (p++[r]) with e | e
      · exact .inl e
      · exact .inr ⟨(p.length,j),(last_dom p r j).2 lt,A.trans (last_prefix p r j).symm,e⟩
    · have z : j=r.length := by omega
      rw [z,last_prefix,List.take_of_length_le (by simp)] at A
      exact (C A).elim

theorem append_prefix_cases (c : IndexChain) (n : Next) {q : Grid}
    (P : ProperPrefix q (append c.rows n)) : q=c.rows ∨ ProperPrefix q c.rows := by
  cases n with
  | kappa y => exact prefix_kappa_cases c.rows y P
  | nu y =>
    let p := c.rows.dropLast
    let r := c.rows.getLast c.nonempty
    have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
    rw [E,append_nu_form] at P
    rw [E]
    exact prefix_nu_cases p r y P

theorem parent_prefix (c : IndexChain) (n : Next) : ProperPrefix c.rows (append c.rows n) := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have r0 : 0 < r.length := List.length_pos_iff.2 (c.nonemptyRow r (List.getLast_mem _))
  have J : r.length-1+1=r.length := by omega
  have q : (p.length,r.length-1)∈dom c.rows := by rw [E]; exact (last_dom _ _ _).2 (by omega)
  have X : c.rows=indexPrefix c.rows p.length (r.length-1) := by
    conv_rhs => rw [E,last_prefix,J,List.take_length]
    exact E
  have diff : c.rows ≠ append c.rows n := by
    intro root
    have bad := append_one c.nonempty n
    have len := congrArg (List.length ∘ List.flatten) root
    change c.rows.flatten.length=(append c.rows n).flatten.length at len
    omega
  refine ⟨(p.length,r.length-1),?_,?_,diff⟩
  · cases n with
    | kappa y =>
      exact (old_prefix_under_suffix c.rows [[y]] (by rw [E]; simp) _).1.2 q
    | nu y =>
      rw [E,append_nu_form]
      exact (last_dom _ _ _).2 (by simp)
  · cases n with
    | kappa y =>
      exact X.trans (old_prefix_under_suffix c.rows [[y]] (by rw [E]; simp) _).2.symm
    | nu y =>
      rw [E,append_nu_form,last_prefix,J,List.take_append_of_le_length le_rfl,List.take_length]

def Rejection (g : Grid) (p : Pos) : Prop :=
  (rowAt g g.length).length=1 ∧ CriticalAt g p ∧
    endpoint g g.length 1=endpoint g (p.1+1) (p.2+1)

theorem terminalGuard_not_iff (g : Grid) : ¬ TerminalGuard g ↔ ∃! p, Rejection g p := by
  unfold TerminalGuard Rejection
  push Not
  constructor
  · rintro ⟨l,p,H,E⟩
    exact ⟨p,⟨l,H,E⟩,fun q h => critical_unique h.2.1 H⟩
  · rintro ⟨p,⟨l,H,E⟩,_⟩
    exact ⟨l,p,H,E⟩

theorem tracking_step_iff_guard (c d : IndexChain) (H : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) (T : Tracking c) (S : ec c=some d.rows) :
    Tracking d ↔ TerminalGuard d.rows := by
  constructor
  · exact fun Q => (tracking_iff d).1 Q |>.2.2
  · intro guard
    apply (tracking_iff d).2
    refine ⟨(guarded_step_closure c d H nz S).1,?_ ,guard⟩
    intro p P
    unfold ec at S
    cases A : indexOf c with
    | none => simp [A] at S
    | some a =>
      have e : append c.rows a=d.rows := by simpa [A] using S
      rw [← e] at P
      rcases append_prefix_cases c a P with q | q
      · have E : p=c := by cases p; cases c; cases q; rfl
        exact E.symm ▸ T
      · exact tracking_prefix T q

theorem first_rejection_unique (c d : IndexChain) (H : GuardedRegular c)
    (nz : c.rows ≠ [[0]]) (T : Tracking c) (S : ec c=some d.rows) (N : ¬ Tracking d) :
    ∃! p, Rejection d.rows p :=
  (terminalGuard_not_iff _).1 (fun h => N ((tracking_step_iff_guard c d H nz T S).2 h))

theorem tracking_parent (c d : IndexChain) (S : ec c=some d.rows) (T : Tracking d) :
    Tracking c := by
  unfold ec at S
  cases A : indexOf c with
  | none => simp [A] at S
  | some a =>
    have e : append c.rows a=d.rows := by simpa [A] using S
    exact tracking_prefix T (e ▸ parent_prefix c a)
end
end LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
#print axioms append_prefix_cases
#print axioms parent_prefix
#print axioms first_rejection_unique
#print axioms tracking_parent
