import LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent

namespace LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent
noncomputable section

abbrev History := List (ℕ × O)
def indexedHistory : ℕ → Grid → History
  | _,[] => []
  | k,r::g => indexedHistory (k+1) g ++
    if 1 < r.length then [(k,tEnd (headVal r))] else []

def history (g : Grid) : List O := (indexedHistory 0 g).map Prod.snd

theorem history_lookup {n : ℕ} {g : Grid} {i : ℕ} {x : O} :
    (i,x)∈indexedHistory n g ↔ n  ≤  i ∧
      ∃ r, g[i-n]?=some r ∧ 1 < r.length ∧ x=tEnd (headVal r) := by
  induction g generalizing n with
  | nil => simp [indexedHistory]
  | cons r g ih =>
    rw [indexedHistory,List.mem_append]
    by_cases E : i=n
    · subst i
      rw [ih]
      simp only [Nat.not_succ_le_self,false_and,false_or,tsub_self,List.getElem?_cons_zero,Option.some.injEq]
      by_cases u : 1 < r.length <;> simp [u]
    · by_cases h : n ≤ i
      · have G : i-n=(i-(n+1))+1 := by omega
        have h' : n+1 ≤ i := by omega
        rw [ih,G]
        by_cases u : 1 < r.length <;> simp [u,h,h',E]
      · have h' : ¬ n+1 ≤ i := by omega
        rw [ih]
        by_cases u : 1 < r.length <;> simp [u,h,h',E]

theorem history_sorted (g : Grid) (n : ℕ) :
    (indexedHistory n g).Pairwise (fun a b => b.1 < a.1) := by
  induction g generalizing n with
  | nil => exact .nil
  | cons r g ih =>
    rw [indexedHistory]
    split
    · refine List.pairwise_append.2 ⟨ih _,by simp,?_⟩
      rintro ⟨i,x⟩ hm b hb
      have e : b=(n,tEnd (headVal r)) := List.mem_singleton.1 hb
      subst b
      exact (history_lookup.1 hm).1
    · simpa using ih (n+1)

private theorem found_max {g : Grid} {z : O} {b : ℕ × O}
    (h : (indexedHistory 0 g).find? (fun a => decide (a.2  ≤  z))=some b) :
    b∈indexedHistory 0 g ∧ b.2 ≤ z ∧
      ∀ a∈indexedHistory 0 g, a.2 ≤ z → a.1 ≤ b.1 := by
  obtain ⟨bz,p,q,e,E⟩ := List.find?_eq_some_iff_append.1 h
  refine ⟨e ▸ List.mem_append.2 (.inr (by simp)),of_decide_eq_true bz,?_⟩
  intro a am az
  rw [e] at am
  rcases List.mem_append.1 am with hm|hm
  · have no := E a hm
    simp [az] at no
  · rcases List.mem_cons.1 hm with rfl|hm
    · exact le_rfl
    · have H := history_sorted g 0
      rw [e] at H
      exact ((List.pairwise_cons.1 (List.pairwise_append.1 H).2.1).1 a hm).le

private theorem value_lookup (z : O) (ls : History) :
    latestUnit z (ls.map Prod.snd) =
      ((ls.find? (fun a => decide (a.2  ≤  z))).map Prod.snd).getD 1 := by
  induction ls with
  | nil => rfl
  | cons a r ih => by_cases h : a.2  ≤  z <;> simp [latestUnit,h,ih]

theorem indexedHistory_append (n : ℕ) (g : Grid) (r : List O) :
    indexedHistory n (g++[r]) =
      (if 1 < r.length then [(n+g.length,tEnd (headVal r))] else []) ++ indexedHistory n g := by
  induction g generalizing n with
  | nil => simp [indexedHistory]
  | cons t g ih =>
    simp only [List.cons_append,indexedHistory,ih,List.length_cons]
    rw [List.append_assoc,show n+1+g.length=n+(g.length+1) by omega]

theorem history_append (g : Grid) (r : List O) :
    history (g++[r]) = (if 1 < r.length then [tEnd (headVal r)] else []) ++ history g := by
  rw [history,indexedHistory_append,List.map_append,history]
  split <;> simp

private theorem endpoint_lookup {r : Grid} {j : ℕ} {row : List O} (h : r[j]?=some row) :
    endpoint r (j+1) 1=tEnd (headVal row) := by
  unfold endpoint nth entryAt
  rw [Nat.add_sub_cancel,h]
  cases row <;> rfl

private theorem row_at_end (g : Grid) (r : List O) :
    (g++[r])[g.length]?=some r := by
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem unit_projection (g : Grid) (r : List O) (core : (initialSegment (g++[r])).1=0)
    (narrow : ∀ row∈g, row.length ≤ 2) :
    (unit (g++[r]) (g.length+1)).value=latestUnit (tEnd (headVal r)) (history g) := by
  let z := tEnd (headVal r)
  let S := g++[r]
  let i := g.length+1
  have Z : endpoint S i 1=z := endpoint_lookup (row_at_end g r)
  have lookup : ∀ b : Pos, Eligible S i b ↔ b.2=0 ∧
      ∃ y, (b.1,y)∈indexedHistory 0 g ∧ y ≤ z := by
    intro b
    constructor
    · rintro ⟨row,h,bi,bj,ba⟩
      have b1 : b.1 < g.length := by dsimp [i] at bi; omega
      change (g++[r])[b.1]?=some row at h
      rw [List.getElem?_append_left b1] at h
      have W := narrow row (List.mem_of_getElem? h)
      have b2 : b.2=0 := by omega
      refine ⟨b2,tEnd (headVal row),history_lookup.2 ⟨zero_le, row,?_,by omega,rfl⟩,?_⟩
      · simpa using h
      · rw [← Z,← endpoint_lookup (show S[b.1]?=some row by rwa [List.getElem?_append_left b1])]
        simpa [b2] using ba
    · rintro ⟨b2,y,hm,yz⟩
      obtain ⟨_,row,h,w,e⟩ := history_lookup.1 hm
      have H : g[b.1]?=some row := by simpa using h
      have lt := (List.getElem?_eq_some_iff.1 H).choose
      have V : S[b.1]?=some row := by rwa [List.getElem?_append_left lt]
      refine ⟨row,V,by dsimp [i]; omega,by omega,?_⟩
      rw [b2,endpoint_lookup V,Z,← e]
      exact yz
  change (unit S i).value=latestUnit z (history g)
  rw [history,value_lookup]
  cases hFind : (indexedHistory 0 g).find? (fun a => decide (a.2  ≤  z)) with
  | none =>
    have H : ¬ (candidates S i).Nonempty := by
      rintro ⟨b,hb⟩
      have E : Eligible S i (ofLex b) :=
        candidate_exact.1 (show toLex (ofLex b)∈candidates S i from hb)
      obtain ⟨_,y,hm,hy⟩ := (lookup _).1 E
      exact (List.find?_eq_none.1 hFind _ hm) (decide_eq_true hy)
    rw [unit_virtual H,core_fallback_unit core]
    rfl
  | some q =>
    have ⟨qm,qz,mx⟩ := found_max hFind
    have el : Eligible S i (q.1,0) := (lookup _).2 ⟨rfl,q.2,by simpa using qm,qz⟩
    obtain ⟨b,bE,BM,_,val⟩ := unit_max (show (candidates S i).Nonempty from ⟨_,candidate_exact.2 el⟩)
    obtain ⟨b0,v,vm,vz⟩ := (lookup _).1 bE
    have right : b.1 ≤ q.1 := mx (b.1,v) vm vz
    have E := Prod.Lex.toLex_le_toLex.1 (BM _ el)
    have left : q.1 ≤ b.1 := E.elim (fun h => h.le) (fun h => h.1.le)
    have eq : b.1=q.1 := le_antisymm right left
    obtain ⟨_,row,rr,_,x⟩ := history_lookup.1 vm
    obtain ⟨_,row',rr',_,x'⟩ := history_lookup.1 qm
    have H : row=row' := by rw [eq] at rr; exact Option.some.inj (rr.symm.trans rr')
    have b1 : b.1 < g.length := by
      have e : g[b.1]?=some row := by simpa using rr
      exact (List.getElem?_eq_some_iff.1 e).choose
    have ep : endpoint S (b.1+1) 1=tEnd (headVal row) := by
      apply endpoint_lookup
      rwa [List.getElem?_append_left b1,← Nat.sub_zero b.1]
    rw [val,b0,ep,H,← x']
    rfl

end
end LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
open LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
#print axioms history_lookup
#print axioms history_append
#print axioms unit_projection
