import LogicUnity.CrossRepo.Wilken2021W151StackCriticalWindows

namespace LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
noncomputable section

def CleanAfter (g : Grid) (a : Event) : Prop :=
  a∈historyAt 0 g ∧ ∀ b∈historyAt 0 g, toLex a.1 < toLex b.1 → a.2 < b.2

theorem exact_query {g : Grid} {a : Event} (H : CleanAfter g a) :
    query a.2 (historyAt 0 g)=some a := by
  obtain ⟨before,after,E,_⟩ := history_partial_split H.1
  apply List.find?_eq_some_iff_append.2
  exact ⟨by simp,before,after,E,fun b bm => by
    have P := history_descending g 0
    rw [E] at P
    have A := (List.pairwise_append.1 P).2.2 b bm a (by simp)
    simp [(H.2 b (E ▸ List.mem_append_left _ bm) A).not_ge]⟩

theorem terminal_unit {g : Grid} {a : Event} (H : CleanAfter g a) {x : O} (nz : x ≠ 0)
    (E : tEnd x=a.2) :
    (unit (g++[[x]]) (g.length+1)).address=(a.1.1+1,a.1.2+1) ∧
    (unit (g++[[x]]) (g.length+1)).value=a.2 ∧
    ∃ c, x = a.2 * (c+1) := by
  have Q : query (tEnd (headVal [x])) (compress (historyAt 0 g))=some a := by
    rw [query_compress]
    simpa [headVal,E] using exact_query H
  obtain ⟨P,V⟩ := named_unit_exact g [x] Q
  exact ⟨P,V,by simpa [E] using exists_eq_tEnd_mul nz⟩

theorem row_events_append (i : ℕ) (r : List O) (v : O) (N : r ≠ []) :
    rowEvents i (r++[v]) = ((i,r.length-1), tEnd (r[r.length-1]?.getD 0)) :: rowEvents i r := by
  have L : (r++[v]).length-1=(r.length-1)+1 := by
    simp only [List.length_append,List.length_singleton]
    have h := List.length_pos_iff.2 N
    omega
  rw [rowEvents, L, List.range_succ, List.map_append,List.reverse_append]
  have E : ∀ j∈List.range ((r.length)-1), (r++[v])[j]?=r[j]? := fun j h =>
    List.getElem?_append_left ((List.mem_range.1 h).trans_le (Nat.sub_le ..))
  have K : (r++[v])[r.length-1]?=r[r.length-1]? :=
    List.getElem?_append_left (by have h := List.length_pos_iff.2 N; omega)
  simp only [List.map_singleton,List.reverse_singleton,List.singleton_append, K]
  congr 2
  apply List.map_congr_left
  intro j h
  rw [E j h]

theorem history_kappa (g : Grid) (x : O) : historyAt 0 (g++[[x]])=historyAt 0 g := by
  rw [historyAt_append]
  simp [historyAt,rowEvents]

theorem history_nu (p : Grid) (r : List O) (v : O) (N : r ≠ []) :
    historyAt 0 (p++[r++[v]]) = ((p.length,r.length-1),tEnd (r[r.length-1]?.getD 0))::
      historyAt 0 (p++[r]) := by
  rw [historyAt_append,historyAt_append]
  simp [historyAt,row_events_append _ _ _ N]

theorem clean_after_kappa {g : Grid} {a : Event} (H : CleanAfter g a) (x : O) :
    CleanAfter (g++[[x]]) a := by simpa only [CleanAfter,history_kappa] using H

theorem clean_after_nu {p : Grid} {r : List O} {a : Event} (H : CleanAfter (p++[r]) a)
    (v : O) (N : r ≠ []) (large : a.2 < tEnd (r[r.length-1]?.getD 0)) :
    CleanAfter (p++[r++[v]]) a := by
  unfold CleanAfter
  rw [history_nu p r v N]
  refine ⟨List.mem_cons_of_mem _ H.1,?_⟩
  intro e m order
  rcases List.mem_cons.1 m with rfl | old
  · exact large
  · exact H.2 e old order

theorem critical_event {g : Grid} {p : Pos} (P : CriticalAt g p) :
    (p,endpoint g (p.1+1) (p.2+1))∈historyAt 0 g := by
  obtain ⟨u,v,U,V,_⟩ := P.1.1
  unfold entryAt at U V
  cases R : g[p.1]? with
  | none => simp [R] at U
  | some r =>
    rw [R,Option.bind_some] at U V
    have l := (List.getElem?_eq_some_iff.1 V).choose
    refine historyAt_mem.2 ⟨Nat.zero_le _,r,by simpa using R,l,?_⟩
    unfold endpoint nth entryAt
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,R,Option.bind_some]
    
theorem clean_initial_critical {g : Grid} {p : Pos} (P : CriticalAt g p)
    (row : p.1+1=g.length)
    (col : p.2+2=(rowAt g g.length).length) :
    CleanAfter g (p,endpoint g (p.1+1) (p.2+1)) := by
  refine ⟨critical_event P,?_⟩
  intro b bm later
  change toLex p < toLex b.1 at later
  obtain ⟨_,r,R,br,_⟩ := historyAt_mem.1 bm
  simp only [Nat.sub_zero] at R
  have bi := (List.getElem?_eq_some_iff.1 R).choose
  have eq : b.1.1=p.1 := by
    rcases Prod.Lex.toLex_lt_toLex.1 later with h | h
    · omega
    · exact h.1.symm
  have R' : g[p.1]?=some r := by rwa [← eq]
  have r' : r=rowAt g g.length := by
    unfold rowAt
    rw [← row,Nat.add_sub_cancel,R']
    rfl
  rw [r',← col] at br
  rcases Prod.Lex.toLex_lt_toLex.1 later with h | h
  · omega
  · have hi := h.2
    omega

#print axioms terminal_unit
#print axioms clean_initial_critical
#print axioms clean_after_kappa
#print axioms clean_after_nu
end
end LogicUnity.CrossRepo.Wilken2021W152ExactCriticalUnit
