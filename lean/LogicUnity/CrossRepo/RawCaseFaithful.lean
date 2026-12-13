import LogicUnity.CrossRepo.RawBLPWellFormed

/-! The clauses of Qi's rank definition do not overlap on valid patterns.
His Definition of r(p) lists "p is not copyable" beside "p is of successor
type" and "p is of limit type" without an order. `Raw.case` tests
copyability first. This file proves that on a valid pattern a last row of
successor or limit type is always copyable, so the order of the tests does
not matter: `case p = .del` only when the last row is transient, and
`case p = kind p` otherwise. -/
namespace LogicUnity.CrossRepo.RawCaseFaithful

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed

theorem head_row {P : Pat} (v : Valid P) : ∃ T,P=([0,1,2],1)::T := by
  obtain ⟨T,rfl⟩ := v.starts
  exact ⟨_,rfl⟩

theorem five_shape {s : Row} (t : s.take 3=[0,1,2]) (n : s.length=5) :
    ∃ a b,s=[0,1,2,a,b] := by
  match s,n with
  | [x,y,z,a,b],_ =>
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at t
    obtain ⟨rfl,rfl,rfl⟩ := t
    exact ⟨a,b,rfl⟩

theorem six_shape {s : Row} (t : s.take 3=[0,1,2]) (n : s.length=6) :
    ∃ a b c,s=[0,1,2,a,b,c] := by
  match s,n with
  | [x,y,z,a,b,c],_ =>
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at t
    obtain ⟨rfl,rfl,rfl⟩ := t
    exact ⟨a,b,c,rfl⟩

/-- A last row `(0,1,2,a,b)` of step 2 copies the first row. -/
theorem copied_five (T : Pat) (a b : ℕ) :
    copiedWith (([0,1,2],1)::T) [0,1,2,a,b] 2≠none := by
  simp [copiedWith,fromEnd,ap,apEntry,optMap]

/-- A last row `(0,1,2,a,b,c)` of step 3 copies the first row. -/
theorem copied_six (T : Pat) (a b c : ℕ) :
    copiedWith (([0,1,2],1)::T) [0,1,2,a,b,c] 3≠none := by
  simp [copiedWith,fromEnd,ap,apEntry,optMap]

/-- On a valid pattern a last row of successor or limit type is copyable. -/
theorem copyable_of_kind {P : Pat} (v : Valid P)
    (k : kind P=.successor ∨ kind P=.limit) : copied P≠none := by
  have len : P.length≠2 := by
    intro h; rcases k with k|k <;> simp [kind,h] at k
  obtain ⟨T,rfl⟩ := head_row v
  have ne : (([0,1,2],1)::T : Pat)≠[] := by simp
  obtain ⟨⟨s,l⟩,last⟩ : ∃ r,(([0,1,2],1)::T : Pat).getLast?=some r :=
    ⟨_,List.getLast?_eq_getLast_of_ne_nil ne⟩
  have mem : (s,l)∈(([0,1,2],1)::T : Pat) := List.mem_of_getLast? last
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  have row := v.rows i hi
  rw [eq] at row
  have step := row.step
  unfold copied
  rw [if_neg len,last]
  unfold kind at k
  rw [if_neg len,last] at k
  simp only at k
  by_cases lim : s.take 3=[0,1,2] ∧ s.length=6 ∧ l=3
  · obtain ⟨t,n,rfl⟩ := lim
    obtain ⟨a,b,c,rfl⟩ := six_shape t n
    exact copied_six T a b c
  · rw [if_neg lim] at k
    by_cases suc : s.take 3=[0,1,2] ∧ s.length=5
    · obtain ⟨t,n⟩ := suc
      obtain ⟨a,b,rfl⟩ := five_shape t n
      have l2 : l=2 := by
        rcases step with o|e|b' <;> simp_all; omega
      subst l2
      exact copied_five T a b
    · rw [if_neg suc] at k
      rcases k with k|k <;> cases k

theorem kind_cases {P : Pat} (len : P.length≠2) :
    kind P=.M ∨ kind P=.successor ∨ kind P=.limit := by
  unfold kind
  rw [if_neg len]
  split
  · exact .inl rfl
  · split_ifs
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inl rfl

/-- Only a transient last row can fail to be copyable. -/
theorem del_only_transient {P : Pat} (v : Valid P) (c : Raw.case P=.del) : kind P=.M := by
  have len : P.length≠2 := by intro h; simp [Raw.case,h] at c
  rcases kind_cases len with k|k|k
  · exact k
  · have := copyable_of_kind v (.inl k)
    simp [Raw.case,len,this,k] at c
  · have := copyable_of_kind v (.inr k)
    simp [Raw.case,len,this,k] at c

/-- With a last row of successor or limit type, the case is the type. -/
theorem case_eq_kind {P : Pat} (v : Valid P)
    (k : kind P=.successor ∨ kind P=.limit) : Raw.case P=kind P := by
  have len : P.length≠2 := by
    intro h; rcases k with k|k <;> simp [kind,h] at k
  simp [Raw.case,len,copyable_of_kind v k]

end LogicUnity.CrossRepo.RawCaseFaithful

#print axioms LogicUnity.CrossRepo.RawCaseFaithful.copyable_of_kind
#print axioms LogicUnity.CrossRepo.RawCaseFaithful.del_only_transient
#print axioms LogicUnity.CrossRepo.RawCaseFaithful.case_eq_kind
