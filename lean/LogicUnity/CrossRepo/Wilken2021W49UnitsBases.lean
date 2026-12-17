import LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation

namespace LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation

noncomputable section

abbrev Pos := ℕ × ℕ

/-- External unit/base addresses use the paper's one-based rows and columns.
Column zero is reserved for virtual segment-root addresses. -/
structure UnitRef where
  address : Pos
  value : O

def nth (r : Grid) (i j : ℕ) : O := (entryAt r (i-1) (j-1)).getD 0
def endpoint (r : Grid) (i j : ℕ) : O := tEnd (nth r i j)

/-- Candidates are enumerated with zero-based offsets. The printed column
j must be non-final in an earlier row, and its endpoint may not exceed
the endpoint at the current row head. -/
def Eligible (r : Grid) (i : ℕ) (b : Pos) : Prop :=
  ∃ row, r[b.1]?=some row ∧ b.1+1< i ∧ b.2+1< row.length ∧
    endpoint r (b.1+1) (b.2+1)≤ endpoint r i 1

private theorem row_le_flatten {r : Grid} {a : List O} (h : a∈r) : a.length≤ r.flatten.length := by
  induction r with
  | nil => exact (List.not_mem_nil h).elim
  | cons row rows ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp only [List.flatten_cons,List.length_append]
      exact (ih h).trans (Nat.le_add_left _ _)

def candidates (r : Grid) (i : ℕ) : Finset (Lex Pos) :=
  (((Finset.range i) ×ˢ (Finset.range (r.flatten.length+1))).filter (Eligible r i)).image toLex

theorem candidate_exact {r : Grid} {i : ℕ} {b : Pos} :
    toLex b ∈ candidates r i ↔ Eligible r i b := by
  unfold candidates
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,eq⟩
    have ab := toLex.injective eq
    subst b
    exact (Finset.mem_filter.1 ha).2
  · intro h
    obtain ⟨row,hr,bi,bj,bv⟩ := h
    obtain ⟨j,e⟩ := List.getElem?_eq_some_iff.1 hr
    have m : row∈r := e ▸ List.getElem_mem j
    have l := row_le_flatten m
    refine ⟨b,Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩,⟨row,hr,bi,bj,bv⟩⟩,rfl⟩

def fallback (r : Grid) (i : ℕ) : UnitRef :=
  match ((signature r).filter (fun b => decide (b.1≤ i))).getLast? with
  | some m => ⟨(m.1,0),1+upsilon (m.2.1+(m.2.2:O))⟩
  | none => ⟨(1,0),1+upsilon (initialSegment r).1⟩

/-- Definitions 3.59–3.60. The Finset maximum implements literal
lex-greatest eligibility; a virtual segment unit is used only when none exists. -/
def unit (r : Grid) (i : ℕ) : UnitRef :=
  if h : (candidates r i).Nonempty then
    let p := ofLex ((candidates r i).max' h)
    ⟨(p.1+1,p.2+1),endpoint r (p.1+1) (p.2+1)⟩
  else fallback r i

theorem unit_max {r : Grid} {i : ℕ} (h : (candidates r i).Nonempty) :
    ∃ b : Pos, Eligible r i b ∧ (∀ p, Eligible r i p → toLex p≤ toLex b) ∧
      (unit r i).address=(b.1+1,b.2+1) ∧ (unit r i).value=endpoint r (b.1+1) (b.2+1) := by
  let b := ofLex ((candidates r i).max' h)
  have e : toLex b∈candidates r i := Finset.max'_mem _ h
  refine ⟨b,candidate_exact.1 e,fun p hp => Finset.le_max' _ _ (candidate_exact.2 hp),?_,?_⟩
  · rw [unit,dif_pos h]
  · rw [unit,dif_pos h]

theorem unit_virtual {r : Grid} {i : ℕ} (h : ¬(candidates r i).Nonempty) :
    unit r i=fallback r i := dif_neg h

private theorem getLast_mem {α : Type*} {l : List α} {x : α} (h : l.getLast?=some x) : x∈l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simpa using h.symm
    | cons b l =>
      have q : x∈b::l := ih (by simpa using h)
      exact List.mem_cons_of_mem _ q

theorem fallback_zero_column (r : Grid) (i : ℕ) : (fallback r i).address.2=0 := by
  unfold fallback
  split <;> rfl

theorem fallback_row_bound (r : Grid) (i : ℕ) (hi : 1≤ i) : (fallback r i).address.1≤ i := by
  unfold fallback
  split
  · rename_i m e
    have M : m ∈ (signature r).filter (fun b => decide (b.1 ≤ i)) := getLast_mem e
    exact of_decide_eq_true (List.mem_filter.1 M).2
  · exact hi

theorem unit_address_earlier (r : Grid) (i : ℕ) (hi : 1≤ i) :
    toLex (unit r i).address< toLex ((i,1) : Pos) := by
  by_cases p : (candidates r i).Nonempty
  · obtain ⟨b,⟨row,hr,bi,bj,ba⟩,_,q,_⟩ := unit_max p
    rw [q]
    exact Prod.Lex.toLex_lt_toLex.2 (.inl bi)
  · rw [unit_virtual p]
    have le := fallback_row_bound r i hi
    rcases le.eq_or_lt with e | lt
    · have eq : (fallback r i).address=(i,0) :=
        Prod.ext e (fallback_zero_column r i)
      rw [eq]
      exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Nat.zero_lt_one⟩)
    · exact Prod.Lex.toLex_lt_toLex.2 (.inl lt)

def baseAt (r : Grid) (i j : ℕ) : UnitRef :=
  if j≤1 then unit r i else ⟨(i,j-1),endpoint r i (j-1)⟩

def maxBase (r : Grid) (i : ℕ) : UnitRef :=
  baseAt r i ((r[i-1]?).getD []).length

theorem base_previous_column (r : Grid) (i j : ℕ) (h : 1< j) :
    baseAt r i j=⟨(i,j-1),endpoint r i (j-1)⟩ := if_neg h.not_ge

theorem base_address_earlier (r : Grid) (i j : ℕ) (hi : 1≤ i) (hj : 1≤ j) :
    toLex (baseAt r i j).address< toLex ((i,j) : Pos) := by
  rcases hj.eq_or_lt with e | l
  · subst j
    simpa [baseAt] using unit_address_earlier r i hi
  · rw [base_previous_column r i j l]
    exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, by change j-1<j; omega⟩)

private theorem scan_zero_no_mark (r : List O) (i : ℕ) : scan 0 i none r=[] := by
  induction r generalizing i with
  | nil => rfl
  | cons a r ih => simpa [scan,upsilon_zero] using ih (i+1)

theorem core_no_segment_marks {r : Grid} (h : (initialSegment r).1=0) : signature r=[] := by
  unfold signature
  rw [h,scan_zero_no_mark]

theorem core_fallback_unit {r : Grid} (h : (initialSegment r).1=0) (i : ℕ) :
    fallback r i=⟨(1,0),1⟩ := by
  simp [fallback,core_no_segment_marks h,h,upsilon_zero]

/-- Every positive core row has its unit at or below the first endpoint;
the only special value introduced by fallback is the literal unit. -/
theorem core_unit_le_endpoint {r : Grid} (h : (initialSegment r).1=0) (i : ℕ)
    (hp : 0< endpoint r i 1) : (unit r i).value≤ endpoint r i 1 := by
  by_cases c : (candidates r i).Nonempty
  · obtain ⟨b,⟨row,hr,bi,bj,ba⟩,_,_,e⟩ := unit_max c
    exact e.trans_le ba
  · rw [unit_virtual c,core_fallback_unit h]
    exact one_le_iff_pos.2 hp

end
end LogicUnity.CrossRepo.Wilken2021W49UnitsBases


#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.candidate_exact
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.unit_max
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.unit_virtual
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.fallback_row_bound
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.unit_address_earlier
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.base_previous_column
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.base_address_earlier
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.core_no_segment_marks
#print axioms LogicUnity.CrossRepo.Wilken2021W49UnitsBases.core_unit_le_endpoint
