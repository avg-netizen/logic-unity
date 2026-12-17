import LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination

namespace LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
noncomputable section

theorem scan_split (l : O) (i : ℕ) (s : Option Segment) (a b : List O) :
    ∃ t : List Mark, scan l i s (a++b)=scan l i s a++t ∧ ∀ m∈t,i+a.length ≤ m.1 := by
  induction a generalizing i s with
  | nil => exact ⟨scan l i s b,rfl,fun m hm => by simpa using (scan_bounds _ _ _ _ m hm).1⟩
  | cons x a ih =>
    cases s with
    | none =>
      simp only [List.cons_append,scan]
      split
      · obtain ⟨t,T,U⟩ := ih (i+1) (some (upsilonSeg x))
        exact ⟨t,by rw [T]; rfl,by intro m hm; have b := U m hm; simp only [List.length_cons]; omega⟩
      · obtain ⟨t,T,U⟩ := ih (i+1) none
        exact ⟨t,T,by intro m hm; have b := U m hm; simp only [List.length_cons]; omega⟩
    | some v =>
      simp only [List.cons_append,scan]
      split
      · obtain ⟨t,T,U⟩ := ih (i+1) (some (upsilonSeg x))
        exact ⟨t,by rw [T]; rfl,by intro m hm; have b := U m hm; simp only [List.length_cons]; omega⟩
      · obtain ⟨t,T,U⟩ := ih (i+1) (some (upsilonSeg x))
        exact ⟨t,T,by intro m hm; have b := U m hm; simp only [List.length_cons]; omega⟩

theorem initial_append {g : Grid} (N : g ≠ []) (h : Grid) :
    initialSegment (g++h)=initialSegment g := by cases g with
    | nil => exact (N rfl).elim
    | cons => rfl

theorem signature_split {g : Grid} (N : g ≠ []) (h : Grid) :
    ∃ t : List Mark, signature (g++h)=signature g++t ∧ ∀ m∈t,g.length<m.1 := by
  unfold signature
  rw [initial_append N h]
  simp only [assoc,List.map_append]
  obtain ⟨t,T,U⟩ := scan_split (initialSegment g).1 1 none ((g.map (List.map tEnd)).map headVal)
    ((h.map (List.map tEnd)).map headVal)
  exact ⟨t,T,by intro m hm; have B := U m hm; simp only [List.length_map] at B; omega⟩

theorem fallback_append {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (I : i ≤ g.length) :
    fallback (g++h) i=fallback g i := by
  obtain ⟨t,T,U⟩ := signature_split N h
  have E : t.filter (fun b => decide (b.1 ≤ i))=[] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    simp [(I.trans_lt (U x hx)).not_ge]
  simp [fallback,T,List.filter_append,E,initial_append N h]

theorem virtual_append {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (I : i ≤ g.length) :
    virtualRefs (g++h) i=virtualRefs g i := by
  obtain ⟨t,T,U⟩ := signature_split N h
  have E : t.find? (fun m => m.1 == i)=none := by
    apply List.find?_eq_none.2
    intro x hx
    exact fun he => (I.trans_lt (U x hx)).ne (beq_iff_eq.1 he).symm
  simp [virtualRefs,T,List.find?_append,E]

theorem rowAt_append {g : Grid} (h : Grid) {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    rowAt (g++h) i=rowAt g i := by
  unfold rowAt
  rw [List.getElem?_append_left (by omega)]

theorem picked_append {g : Grid} (h : Grid) {i : ℕ} (I : i<g.length) :
    picked (g++h) i=picked g i := by
  unfold picked headArg beforeHistory
  rw [rowAt_append h (by omega) (by omega),List.take_append_of_le_length I.le]

theorem unit_append {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    unit (g++h) i=unit g i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have J : k<g.length := by omega
  have K : k<(g++h).length := by simp; omega
  have E := picked_append h J
  cases A : picked g k with
  | none =>
    rw [picked_virtual K (E.trans A),picked_virtual J A,fallback_append N h I]
  | some a =>
    obtain ⟨L,l⟩ := picked_named K (E.trans A)
    obtain ⟨R,r⟩ := picked_named J A
    cases X : unit (g++h) (k+1)
    cases Y : unit g (k+1)
    simp only [X,Y] at L l R r
    simp [L,R,l,r]

theorem rs_append_rows {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (I : i ≤ g.length) (j : ℕ) :
    rs (g++h) i j=rs g i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases Z : i=0
    · subst i; rw [rs,rs]
    have P : 1 ≤ i := by omega
    have U := unit_append N h P I
    have R : rowRefs (g++h) i j=rowRefs g i j := by simp [rowRefs,rowAt_append h P I]
    by_cases v : (unit g i).address.2=0
    · have q : (unit g i).address.1 ≤ i := by
        rcases Prod.Lex.toLex_lt_toLex.1 (unit_address_earlier g i P) with h | h
        · omega
        · exact h.1.le
      rw [rs_virtual _ P j (U.symm ▸ v),rs_virtual _ P j v,U,R,virtual_append N h (q.trans I)]
    · have l := unit_column_pos_row_lt g P v
      rw [rs_named _ P j (U.symm ▸ v),rs_named _ P j v,U,R,ih _ l (l.le.trans I)]

theorem ref_append_rows {g : Grid} (h : Grid) {i : ℕ} (I : i ≤ g.length+1) (j : ℕ) :
    ref (g++h) i j=ref g i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ k =>
      rw [ref,ref]
      split
      · rw [rowAt_append h (by omega) (by omega),ih (by omega)]
      · rfl

theorem ers_append_rows {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (I : i ≤ g.length) (j : ℕ) :
    ers (g++h) i j=ers g i j := by
  by_cases z : i=0
  · subst i; rfl
  unfold ers
  rw [ref_append_rows h (by omega : i ≤ g.length+1)]
  dsimp only
  split
  · rfl
  · rw [rs_append_rows N h ((ref_row_le g (by omega : 1 ≤ i) j).trans I)]

theorem appended_head_ers {g : Grid} (N : g ≠ []) (a : List O) :
    ers (g++[a]) (g.length+1) 1=ers g g.length (rowAt g g.length).length := by
  have P : 1 ≤ g.length := List.length_pos_iff.2 N
  have r : ref (g++[a]) (g.length+1) 1=ref g g.length (rowAt g g.length).length := by
    obtain ⟨k,H⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g.length ≠ 0)
    rw [H,ref,if_pos le_rfl]
    rw [show k+1=g.length from H.symm,rowAt_append [a] P le_rfl,ref_append_rows [a] (by omega)]
    rw [H]
  unfold ers
  rw [r]
  dsimp only
  split
  · rfl
  · rw [rs_append_rows N [a] ((ref_row_le g P _).trans le_rfl)]
theorem appended_head_after_wide {g : Grid} (N : g≠[]) (a : List O)
    (w : 1 < (rowAt g g.length).length) :
    ers (g++[a]) (g.length+1) 1 = rs g g.length ((rowAt g g.length).length-1) := by
  rw [appended_head_ers N a]
  have P : 1 ≤ g.length := List.length_pos_iff.2 N
  have E : ref g g.length (rowAt g g.length).length = (g.length,(rowAt g g.length).length-1) := by
    generalize List.length g = n at *
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => rw [ref,if_neg w.not_ge]
  have Z : (g.length,(rowAt g g.length).length-1) ≠ ((1,0) : Pos) := by
    intro h
    have q := congrArg Prod.snd h
    simp only at q
    omega
  simp [ers,E,Z]

end
end LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
#print axioms signature_split
#print axioms rs_append_rows
#print axioms ers_append_rows
#print axioms appended_head_ers
#print axioms appended_head_after_wide
