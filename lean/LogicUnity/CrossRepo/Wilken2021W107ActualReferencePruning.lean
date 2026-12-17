import LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix

namespace LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility (rs_append)
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
noncomputable section

def values (r : List Event) : List O := r.reverse.map Prod.snd
def beforeHistory (r : Grid) (i : ℕ) : List Event := historyAt 0 (r.take i)
def headArg (r : Grid) (i : ℕ) : O := tEnd (headVal (rowAt r (i+1)))
def picked (r : Grid) (i : ℕ) : Option Event := query (headArg r i) (compress (beforeHistory r i))

private theorem rowAt_lookup {r : Grid} {i : ℕ} (h : i < r.length) :
    r[i]?=some (rowAt r (i+1)) := by simp [rowAt,List.getElem?_eq_getElem h]

private theorem endpoint_head (r : Grid) (i : ℕ) :
    endpoint r (i+1) 1=headArg r i := by
  unfold endpoint nth entryAt headArg rowAt headVal
  rw [Nat.add_sub_cancel]
  cases h : r[i]? with
  | none => rfl
  | some s => cases s <;> rfl

private theorem endpoint_take {r : Grid} {i k j : ℕ} (lt : k  ≤  i) :
    endpoint (r.take (i+1)) (k+1) (j+1)=endpoint r (k+1) (j+1) := by
  unfold endpoint nth entryAt
  simp [show k < i+1 by omega]

private theorem candidates_take (r : Grid) (i : ℕ) :
    candidates (r.take (i+1)) (i+1)=candidates r (i+1) := by
  ext b
  change toLex (ofLex b)∈_ ↔ toLex (ofLex b)∈_
  rw [candidate_exact,candidate_exact]
  constructor
  · rintro ⟨s,R,lt,w,ep⟩
    have L : (ofLex b).1  ≤  i := by omega
    refine ⟨s,?_,lt,w,?_⟩
    · simpa [List.getElem?_take,show (ofLex b).1 < i+1 by omega] using R
    · simpa [endpoint_take L,endpoint_take (j := 0) (le_rfl : i ≤ i)] using ep
  · rintro ⟨s,R,lt,w,ep⟩
    have L : (ofLex b).1  ≤  i := by omega
    refine ⟨s,?_,lt,w,?_⟩
    · simpa [List.getElem?_take,show (ofLex b).1 < i+1 by omega] using R
    · simpa [endpoint_take L,endpoint_take (j := 0) (le_rfl : i ≤ i)] using ep

theorem picked_named {r : Grid} {i : ℕ} (hi : i < r.length) {a : Event}
    (h : picked r i=some a) :
    (unit r (i+1)).address=(a.1.1+1,a.1.2+1) ∧ (unit r (i+1)).value=a.2 := by
  have len : (r.take i).length=i := by simp [min_eq_left hi.le]
  have pref : r.take (i+1)=r.take i++[rowAt r (i+1)] := by
    rw [List.take_succ_eq_append_getElem hi]
    simp [rowAt,List.getElem?_eq_getElem hi]
  have H := named_unit_exact (r.take i) (rowAt r (i+1)) h
  rw [← pref,len] at H
  have nc : (candidates (r.take (i+1)) (i+1)).Nonempty := by
    by_contra v
    rw [unit_virtual v] at H
    exact (Nat.succ_ne_zero a.1.2) ((congrArg Prod.snd H.1).symm.trans (fallback_zero_column _ _))
  have n := (candidates_take r i) ▸ nc
  have E : unit r (i+1)=unit (r.take (i+1)) (i+1) := by
    rw [unit,dif_pos n,unit,dif_pos nc]
    have V := candidate_exact.1 (show toLex (ofLex ((candidates r (i+1)).max' n))∈candidates r (i+1) from Finset.max'_mem _ n)
    obtain ⟨_,_,lt,_,_⟩ := V
    have L : (ofLex ((candidates r (i+1)).max' n)).1 ≤ i := by omega
    simp only [candidates_take]
    rw [endpoint_take L]
  exact E ▸ H

theorem picked_virtual {r : Grid} {i : ℕ} (hi : i < r.length) (h : picked r i=none) :
    unit r (i+1)=fallback r (i+1) := by
  have pref : r.take (i+1)=r.take i++[rowAt r (i+1)] := by
    rw [List.take_succ_eq_append_getElem hi]
    simp [rowAt,List.getElem?_eq_getElem hi]
  apply unit_virtual
  rintro ⟨q,hq⟩
  rw [← candidates_take r i,pref] at hq
  have len : (r.take i).length=i := by simp [min_eq_left hi.le]
  have E := candidate_exact.1 (show toLex (ofLex q)∈candidates (r.take i++[rowAt r (i+1)]) ((r.take i).length+1)
    from by rwa [len])
  obtain ⟨v,vm,vh⟩ := (eligibility_projection _ _ _).1 E
  change query (headArg r i) (compress (historyAt 0 (r.take i)))=none at h
  rw [query_compress] at h
  exact (List.find?_eq_none.1 h _ vm) (decide_eq_true vh)

private theorem batch_repr {r : Grid} {i j : ℕ} (jh : j < (rowAt r (i+1)).length) :
    rowEvents i ((rowAt r (i+1)).take (j+1))=
      ((List.range j).map (fun k => ((i,k),tEnd ((rowAt r (i+1))[k]?.getD 0)))).reverse := by
  unfold rowEvents
  rw [List.length_take,min_eq_left (by omega),Nat.add_sub_cancel]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.getElem?_take,if_pos (by have t := List.mem_range.1 hk; omega)]

private theorem batch_values {r : Grid} {i j : ℕ} (jh : j < (rowAt r (i+1)).length) :
    values (rowEvents i ((rowAt r (i+1)).take (j+1)))=rowRefs r (i+1) j := by
  rw [batch_repr jh,values,List.reverse_reverse,List.map_map]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map,rowRefs,List.getElem?_map,List.getElem?_take]
  by_cases kj : k < j
  · rw [List.getElem?_range kj,if_pos kj]
    simp [List.getElem?_eq_getElem (kj.trans jh)]
  · rw [List.getElem?_eq_none (by simp; omega),if_neg kj]
    rfl

private theorem batch_sorted {r : Grid} (nu : NuRegularRows r) {i j : ℕ} (hi : i < r.length)
    (jh : j < (rowAt r (i+1)).length) :
    (rowEvents i ((rowAt r (i+1)).take (j+1))).Pairwise (fun a b => b.2 ≤ a.2) := by
  rw [batch_repr jh,List.pairwise_reverse,List.pairwise_map]
  have M := List.mem_of_getElem? (rowAt_lookup hi)
  have pw := (nu _ M).1
  apply List.pairwise_iff_getElem.2
  intro x y lx ly lt
  simp only [List.length_range] at lx ly
  rw [List.getElem_range,List.getElem_range]
  have hx : x < (rowAt r (i+1)).dropLast.length := by rw [List.length_dropLast]; omega
  have hy : y < (rowAt r (i+1)).dropLast.length := by rw [List.length_dropLast]; omega
  have P := List.pairwise_iff_getElem.1 pw x y hx hy lt
  rw [List.getElem_dropLast,List.getElem_dropLast] at P
  simp only [List.getElem?_eq_getElem (lx.trans jh),List.getElem?_eq_getElem (ly.trans jh),Option.getD_some]
  exact P.le

private theorem batch_last {r : Grid} {i j : ℕ} (p : 1 ≤ j) (q : j < (rowAt r (i+1)).length) :
    (rowEvents i ((rowAt r (i+1)).take (j+1))).getLast?=some ((i,0),headArg r i) := by
  rw [batch_repr q,List.getLast?_reverse]
  cases j with
  | zero => omega
  | succ n =>
    simp [List.head?_range,headArg,headVal]
    cases rowAt r (i+1) <;> rfl

theorem partial_compact {r : Grid} (nu : NuRegularRows r) {i j : ℕ} (hi : i < r.length)
    (p : 1 ≤ j) (q : j < (rowAt r (i+1)).length) :
    values (compress (partialHistory r i (j-1))) =
      values (prune (headArg r i) (compress (beforeHistory r i)))++rowRefs r (i+1) j := by
  have e : j-1+2=j+1 := by omega
  have B : (r[i]?).getD []=rowAt r (i+1) := by simp [rowAt]
  unfold partialHistory
  rw [B,e,compress_descending_batch (batch_sorted nu hi q) (batch_last p q)]
  unfold beforeHistory
  simp only [values,List.reverse_append,List.map_append]
  have E := batch_values q
  exact congrArg (fun s => _++s) E

theorem actual_refs_pruned (r : Grid) (nu : NuRegularRows r) (i : ℕ) (hi : i < r.length) :
    ∃ P : List O, ((initialSegment r).1=0 → P=[]) ∧
      rs r (i+1) 0 = P++values (prune (headArg r i) (compress (beforeHistory r i))) ∧
      ∀ j, 1 ≤ j → j < (rowAt r (i+1)).length →
        rs r (i+1) j=P++values (compress (partialHistory r i (j-1))) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have extend (P : List O) (p : (initialSegment r).1=0 → P=[])
        (base : rs r (i+1) 0=P++values (prune (headArg r i) (compress (beforeHistory r i)))) :
        ∃ P, ((initialSegment r).1=0 → P=[]) ∧
          rs r (i+1) 0=P++values (prune (headArg r i) (compress (beforeHistory r i))) ∧
          ∀ j, 1 ≤ j → j < (rowAt r (i+1)).length → rs r (i+1) j=P++values (compress (partialHistory r i (j-1))) := by
      refine ⟨P,p,base,?_⟩
      intro j jl jh
      have eq : rs r (i+1) j=rs r (i+1) 0++rowRefs r (i+1) j := by
        by_cases z : (unit r (i+1)).address.2=0
        · rw [rs_virtual _ (by omega) j z,rs_virtual _ (by omega) 0 z]
          simp [rowRefs]
        · rw [rs_named _ (by omega) j z,rs_named _ (by omega) 0 z]
          simp [rowRefs]
      rw [eq,base,partial_compact nu hi jl jh,List.append_assoc]
    cases H : picked r i with
    | none =>
      have U := picked_virtual hi H
      have e : (unit r (i+1)).address.2=0 := by rw [U]; exact fallback_zero_column _ _
      let P := virtualRefs r (unit r (i+1)).address.1
      refine extend P (fun core => by simp [P,virtualRefs,core_no_segment_marks core]) ?_
      rw [rs_virtual r (by omega) 0 e]
      have N := none_suffix ((query_compress _ _).symm.trans H)
      simp [rowRefs,P,values,beforeHistory,N]
    | some a =>
      obtain ⟨U,_⟩ := picked_named hi H
      have e : (unit r (i+1)).address.2≠0 := by simp [U]
      have V : query (headArg r i) (beforeHistory r i)=some a := (query_compress _ _).symm.trans H
      obtain ⟨_,p,q,E,_⟩ := List.find?_eq_some_iff_append.1 V
      have M : a∈beforeHistory r i := E ▸ List.mem_append.2 (.inr (by simp))
      obtain ⟨_,row,hr,ar,_⟩ := historyAt_mem.1 M
      have hr' : (r.take i)[a.1.1]?=some row := by simpa using hr
      have j := (List.getElem?_eq_some_iff.1 hr').choose
      have ki : a.1.1 < i := j.trans_le (List.length_take_le _ _)
      have G : rowAt r (a.1.1+1)=row := by
        change ((r[a.1.1]?).getD [])=row
        rw [List.getElem?_take,if_pos ki] at hr'
        simp [hr']
      obtain ⟨P,core,_,step⟩ := ih a.1.1 ki (ki.trans hi)
      have S := step (a.1.2+1) (by omega) (G.symm ▸ ar)
      refine extend P core ?_
      rw [rs_named r (by omega) 0 e,U]
      change rs r (a.1.1+1) (a.1.2+1)++rowRefs r (i+1) 0=_
      simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
      have W : partialHistory (r.take i) a.1.1 a.1.2=partialHistory r a.1.1 a.1.2 := by
        simp [partialHistory,ki,List.take_take,min_eq_left ki.le]
      rw [S,Nat.add_sub_cancel,beforeHistory,selected_suffix V,W]

end
end LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
#print axioms picked_named
#print axioms picked_virtual
#print axioms partial_compact
#print axioms actual_refs_pruned
