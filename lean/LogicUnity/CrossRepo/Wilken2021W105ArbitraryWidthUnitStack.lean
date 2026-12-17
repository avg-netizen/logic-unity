import LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
import LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection

namespace LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
noncomputable section

abbrev Event := Pos × O

def query (z : O) (H : List Event) : Option Event :=
  H.find? (fun a => decide (a.2  ≤  z))

def prune (z : O) (H : List Event) : List Event :=
  H.dropWhile (fun a => decide (z < a.2))

def compress : List Event → List Event
  | [] => []
  | a::r => a::prune a.2 (compress r)

theorem query_prune {w z : O} (h : w ≤ z) (r : List Event) :
    query w (prune z r)=query w r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases az : z < a.2
    · have n : ¬ a.2 ≤ w := (h.trans_lt az).not_ge
      simpa [prune,query,az,n] using ih
    · simp [prune,az]

theorem query_compress (z : O) (r : List Event) : query z (compress r)=query z r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases az : a.2 ≤ z
    · simp [compress,query,az]
    · have h : z ≤ a.2 := (lt_of_not_ge az).le
      unfold compress
      have A : query z (a::prune a.2 (compress r))=query z (prune a.2 (compress r)) := by simp [query,az]
      rw [A,query_prune h,ih]
      simp [query,az]

theorem prunes_compose {x y : O} (h : x ≤ y) (r : List Event) :
    prune x (prune y r)=prune x r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases az : y < a.2
    · have xz := h.trans_lt az
      simpa [prune,az,xz] using ih
    · simp [prune,az]

private theorem sorted_prune {z : O} {r : List Event}
    (P : r.Pairwise (fun a b => b.2 ≤ a.2)) :
    (prune z r).Pairwise (fun a b => b.2 ≤ a.2) ∧ ∀ a∈prune z r,a.2 ≤ z := by
  induction r with
  | nil => simp [prune]
  | cons a r ih =>
    by_cases lt : z < a.2
    · unfold prune
      rw [List.dropWhile_cons,if_pos (decide_eq_true lt)]
      exact ih (List.pairwise_cons.1 P).2
    · have L : a.2 ≤ z := le_of_not_gt lt
      unfold prune
      rw [List.dropWhile_cons,if_neg (by simp [lt])]
      refine ⟨P,?_⟩
      intro b hb
      exact (List.mem_cons.1 hb).elim (· ▸ L) (fun b => ((List.pairwise_cons.1 P).1 _ b).trans L)

theorem compress_sorted (r : List Event) : (compress r).Pairwise (fun a b => b.2 ≤ a.2) := by
  induction r with
  | nil => exact .nil
  | cons a r ih =>
    rw [compress,List.pairwise_cons]
    exact ⟨fun b hb => (sorted_prune (z := a.2) ih).2 _ hb,(sorted_prune (z := a.2) ih).1⟩

theorem query_is_head (z : O) (r : List Event) :
    query z r=(prune z r).head? := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases lt : z < a.2
    · simpa [query,prune,lt,lt.not_ge] using ih
    · simp [query,prune,lt,le_of_not_gt lt]

def rowEvents (i : ℕ) (s : List O) : List Event :=
  ((List.range (s.length-1)).map (fun j => ((i,j),tEnd (s[j]?.getD 0)))).reverse

def historyAt : ℕ → Grid → List Event
  | _,[] => []
  | i,s::g => historyAt (i+1) g++rowEvents i s

theorem row_event_mem {i : ℕ} {s : List O} {e : Event} :
    e∈rowEvents i s ↔ e.1.1=i ∧ e.1.2+1 < s.length ∧ e.2=tEnd (s[e.1.2]?.getD 0) := by
  rcases e with ⟨⟨k,j⟩,x⟩
  simp only [rowEvents,List.mem_reverse,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨n,nl,⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,by omega,rfl⟩
  · rintro ⟨rfl,h,rfl⟩
    exact ⟨j,by omega,⟨rfl,rfl⟩,rfl⟩

theorem historyAt_mem {i : ℕ} {g : Grid} {e : Event} :
    e∈historyAt i g ↔ i ≤ e.1.1 ∧
      ∃ s, g[e.1.1-i]?=some s ∧ e.1.2+1 < s.length ∧ e.2=tEnd (s[e.1.2]?.getD 0) := by
  induction g generalizing i with
  | nil => simp [historyAt]
  | cons s g ih =>
    rw [historyAt,List.mem_append,ih,row_event_mem]
    by_cases eq : e.1.1=i
    · simp [eq]
    · by_cases le : i ≤ e.1.1
      · have S : e.1.1-i=(e.1.1-(i+1))+1 := by omega
        have J : i+1 ≤ e.1.1 := by omega
        rw [S]
        simp [eq,le,J]
      · have no : ¬i+1 ≤ e.1.1 := by omega
        simp [eq,le,no]

private theorem rowEvents_descending (i : ℕ) (r : List O) :
    (rowEvents i r).Pairwise (fun a b => toLex b.1 < toLex a.1) := by
  rw [rowEvents,List.pairwise_reverse,List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a b h
  apply Prod.Lex.toLex_lt_toLex.2
  exact .inr ⟨rfl,h⟩

theorem history_descending (g : Grid) (i : ℕ) :
    (historyAt i g).Pairwise (fun a b => toLex b.1 < toLex a.1) := by
  induction g generalizing i with
  | nil => exact .nil
  | cons s g ih =>
    rw [historyAt]
    refine List.pairwise_append.2 ⟨ih _,rowEvents_descending _ _,?_⟩
    intro a ha b hb
    have b1 := (row_event_mem.1 hb).1
    have a1 := (historyAt_mem.1 ha).1
    exact Prod.Lex.toLex_lt_toLex.2 (.inl (by omega))

private theorem query_max {g : Grid} {z : O} {a : Event}
    (h : query z (historyAt 0 g)=some a) :
    a∈historyAt 0 g ∧ a.2 ≤ z ∧ ∀ b∈historyAt 0 g, b.2 ≤ z → toLex b.1 ≤ toLex a.1 := by
  obtain ⟨az,p,q,e,E⟩ := List.find?_eq_some_iff_append.1 h
  refine ⟨e ▸ List.mem_append.2 (.inr (by simp)),of_decide_eq_true az,?_⟩
  intro b bm bz
  rw [e] at bm
  rcases List.mem_append.1 bm with m|m
  · have no := E b m
    simp [bz] at no
  · rcases List.mem_cons.1 m with rfl|hm
    · exact le_rfl
    · have H := history_descending g 0
      rw [e] at H
      exact ((List.pairwise_cons.1 (List.pairwise_append.1 H).2.1).1 b hm).le

private theorem endpoint_lookup {r : Grid} {i j : ℕ} {s : List O} (h : r[i]?=some s) :
    endpoint r (i+1) (j+1)=tEnd (s[j]?.getD 0) := by
  simp [endpoint,nth,entryAt,h]

theorem eligibility_projection (g : Grid) (s : List O) (a : Pos) :
    Eligible (g++[s]) (g.length+1) a ↔ ∃ v, (a,v)∈historyAt 0 g ∧ v ≤ tEnd (headVal s) := by
  have E : (g++[s])[g.length]?=some s := by rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  have Z : endpoint (g++[s]) (g.length+1) 1=tEnd (headVal s) := by
    rw [endpoint_lookup (j := 0) E]
    cases s <;> rfl
  constructor
  · rintro ⟨r,R,h,w,b⟩
    have lt : a.1 < g.length := by omega
    have T : g[a.1]?=some r := by rwa [List.getElem?_append_left lt] at R
    refine ⟨tEnd (r[a.2]?.getD 0),historyAt_mem.2 ⟨zero_le,r,by simpa using T,w,rfl⟩,?_⟩
    rw [endpoint_lookup (j := a.2) R,Z] at b
    exact b
  · rintro ⟨v,hm,hd⟩
    obtain ⟨_,r,H,w,e⟩ := historyAt_mem.1 hm
    have R : g[a.1]?=some r := by simpa using H
    have J := (List.getElem?_eq_some_iff.1 R).choose
    have T : (g++[s])[a.1]?=some r := by rwa [List.getElem?_append_left J]
    refine ⟨r,T,by omega,w,?_⟩
    rw [endpoint_lookup T,Z,← e]
    exact hd

theorem named_unit_exact (g : Grid) (s : List O) {a : Event}
    (h : query (tEnd (headVal s)) (compress (historyAt 0 g))=some a) :
    (unit (g++[s]) (g.length+1)).address=(a.1.1+1,a.1.2+1) ∧
      (unit (g++[s]) (g.length+1)).value=a.2 := by
  rw [query_compress] at h
  obtain ⟨mem,az,M⟩ := query_max h
  have ap := (eligibility_projection g s a.1).2 ⟨a.2,by simpa using mem,az⟩
  obtain ⟨b,eb,B,H,V⟩ := unit_max (show (candidates (g++[s]) (g.length+1)).Nonempty from
    ⟨_,candidate_exact.2 ap⟩)
  obtain ⟨v,bm,bz⟩ := (eligibility_projection g s b).1 eb
  have eq : b=a.1 := toLex.injective (le_antisymm (M (b,v) bm bz) (B _ ap))
  rw [eq] at H V
  obtain ⟨r,R,j,w,_⟩ := ap
  obtain ⟨_,r',R',_,e⟩ := historyAt_mem.1 mem
  have Z : (g++[s])[a.1.1]?=some r' := by
    have l : a.1.1 < g.length := by omega
    rw [List.getElem?_append_left l]
    simpa using R'
  exact ⟨H,V.trans ((endpoint_lookup Z).trans e.symm)⟩

theorem virtual_unit_exact (g : Grid) (s : List O)
    (h : query (tEnd (headVal s)) (compress (historyAt 0 g))=none) :
    unit (g++[s]) (g.length+1)=fallback (g++[s]) (g.length+1) := by
  rw [query_compress] at h
  apply unit_virtual
  rintro ⟨b,bm⟩
  have e : Eligible (g++[s]) (g.length+1) (ofLex b) :=
    candidate_exact.1 (show toLex (ofLex b)∈candidates (g++[s]) (g.length+1) from bm)
  obtain ⟨v,vm,V⟩ := (eligibility_projection g s _).1 e
  exact (List.find?_eq_none.1 h _ vm) (decide_eq_true V)

end
end LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
#print axioms query_compress
#print axioms prunes_compose
#print axioms eligibility_projection
#print axioms named_unit_exact
#print axioms virtual_unit_exact
