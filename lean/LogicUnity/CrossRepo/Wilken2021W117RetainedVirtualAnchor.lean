import LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability

namespace LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
noncomputable section
private theorem rowAt_lookup {r : Grid} {i : ℕ} (h : i < r.length) :
    r[i]?=some (rowAt r (i+1)) := by simp [rowAt,List.getElem?_eq_getElem h]
private theorem batch_repr {r : Grid} {i j : ℕ} (jh : j < (rowAt r (i+1)).length) :
    rowEvents i ((rowAt r (i+1)).take (j+1))=
      ((List.range j).map (fun k => ((i,k),tEnd ((rowAt r (i+1))[k]?.getD 0)))).reverse := by
  unfold rowEvents
  rw [List.length_take,min_eq_left (by omega),Nat.add_sub_cancel]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.getElem?_take,if_pos (by have t := List.mem_range.1 hk; omega)]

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


def virtualAt (r : Grid) (i : ℕ) : List O := virtualRefs r (unit r (i+1)).address.1

def origin (i : ℕ) (H : List Event) : ℕ :=
  (H.getLast?.map (fun a => a.1.1)).getD i

theorem partial_eq {r : Grid} (nu : NuRegularRows r) {i j : ℕ} (hi : i < r.length)
    (p : 1 ≤ j) (q : j < (rowAt r (i+1)).length) :
    compress (partialHistory r i (j-1)) =
      rowEvents i ((rowAt r (i+1)).take (j+1))++
        prune (headArg r i) (compress (beforeHistory r i)) := by
  have e : j-1+2=j+1 := by omega
  have B : (r[i]?).getD []=rowAt r (i+1) := by simp [rowAt]
  unfold partialHistory
  rw [B,e,compress_descending_batch (batch_sorted nu hi q) (batch_last p q)]
  rfl

theorem origin_partial {r : Grid} (N : NuRegularRows r) {i j : ℕ}
    (hi : i < r.length) (jl : 1 ≤ j) (jh : j < (rowAt r (i+1)).length) :
    origin i (compress (partialHistory r i (j-1))) =
      origin i (prune (headArg r i) (compress (beforeHistory r i))) := by
  rw [partial_eq N hi jl jh]
  simp only [origin,List.getLast?_append,batch_last jl jh]
  cases (prune (headArg r i) (compress (beforeHistory r i))).getLast? <;> rfl

theorem actual_refs_origin (r : Grid) (nu : NuRegularRows r) (i : ℕ) (hi : i < r.length) :
    let H := prune (headArg r i) (compress (beforeHistory r i))
    rs r (i+1) 0 = virtualAt r (origin i H)++values H ∧
      ∀ j, 1 ≤ j → j < (rowAt r (i+1)).length →
        let K := compress (partialHistory r i (j-1))
        rs r (i+1) j=virtualAt r (origin i K)++values K := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let H := prune (headArg r i) (compress (beforeHistory r i))
    change rs r (i+1) 0=virtualAt r (origin i H)++values H ∧ _
    have base : rs r (i+1) 0=virtualAt r (origin i H)++values H := by
      cases X : picked r i with
      | none =>
        have U := picked_virtual hi X
        have e : (unit r (i+1)).address.2=0 := by rw [U]; exact fallback_zero_column _ _
        have Z := none_suffix ((query_compress _ _).symm.trans X)
        rw [rs_virtual r (by omega) 0 e]
        simp [rowRefs,H,values,beforeHistory,Z,origin,virtualAt]
      | some a =>
        obtain ⟨U,_⟩ := picked_named hi X
        have e : (unit r (i+1)).address.2≠0 := by simp [U]
        have V : query (headArg r i) (beforeHistory r i)=some a := (query_compress _ _).symm.trans X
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
        have S := (ih a.1.1 ki (ki.trans hi)).2 (a.1.2+1) (by omega) (G.symm ▸ ar)
        rw [rs_named r (by omega) 0 e,U]
        change rs r (a.1.1+1) (a.1.2+1)++rowRefs r (i+1) 0=_
        simp only [rowRefs,List.take_zero,List.map_nil,List.append_nil]
        have W : partialHistory (r.take i) a.1.1 a.1.2=partialHistory r a.1.1 a.1.2 := by
          simp [partialHistory,ki,List.take_take,min_eq_left ki.le]
        have K : H=compress (partialHistory r a.1.1 a.1.2) := by
          unfold H beforeHistory
          rw [selected_suffix V,W]
        have Q : H.head?=some a := (query_is_head ..).symm.trans X
        have NL : ∃ b, H.getLast?=some b := by
          cases h : H with
          | nil => simp [h] at Q
          | cons c cs => exact ⟨(c::cs).getLast (by simp),by simp [List.getLast?_eq_some_getLast]⟩
        obtain ⟨b,B⟩ := NL
        dsimp only at S
        rw [Nat.add_sub_cancel,← K] at S
        simpa [origin,B] using S
    refine ⟨base,?_⟩
    intro j jl jh
    dsimp only
    have eq : rs r (i+1) j=rs r (i+1) 0++rowRefs r (i+1) j := by
      by_cases z : (unit r (i+1)).address.2=0
      · rw [rs_virtual r (by omega) j z,rs_virtual r (by omega) 0 z]
        simp [rowRefs]
      · rw [rs_named r (by omega) j z,rs_named r (by omega) 0 z]
        simp [rowRefs]
    rw [eq,base,origin_partial nu hi jl jh,partial_compact nu hi jl jh,List.append_assoc]

theorem prune_retained_last {a : Event} (z : O) (H : List Event)
    (h : (prune z H).getLast?=some a) : H.getLast?=some a := by
  induction H with
  | nil => simp [prune] at h
  | cons b H ih =>
    by_cases Z : z < b.2
    · have M := ih (by simpa [prune,Z] using h)
      rw [show b::H=[b]++H by rfl,List.getLast?_append,M]
      rfl
    · simpa [prune,Z] using h

theorem compress_mem {H : List Event} {a : Event} (h : a∈compress H) : a∈H := by
  induction H with
  | nil => simp [compress] at h
  | cons b H ih =>
    rcases List.mem_cons.1 h with rfl | m
    · simp
    · apply List.mem_cons_of_mem
      exact ih ((List.dropWhile_sublist (l := compress H) (p := fun c => decide (b.2 < c.2))).subset m)

theorem virtualAt_append {g : Grid} (N : g ≠ []) (h : Grid) {i : ℕ} (I : i < g.length) :
    virtualAt (g++h) i=virtualAt g i := by
  unfold virtualAt
  have P : 1 ≤ i+1 := by omega
  rw [unit_append N h P (by omega)]
  have q : (unit g (i+1)).address.1 ≤ i+1 := by
    rcases Prod.Lex.toLex_le_toLex.1 (unit_address_earlier g (i+1) P).le with h | h
    · exact h.le
    · exact h.1.le
  exact virtual_append N h (q.trans I)

theorem surviving_append (p : Grid) (r : List O) (x : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j) (N : NuRegularRows (p++[r]))
    (a : Event) (survives : (prune (tEnd x) (compress (historyAt 0 (p++[r])))).getLast?=some a) :
    let g := p++[r]
    let H := compress (historyAt 0 g)
    let P := virtualAt g a.1.1
    rs g (p.length+1) j=P++values H ∧
      rs (g++[[x]]) (p.length+2) 0=P++(values H).filter (fun b => decide (b ≤ tEnd x)) := by
  let g := p++[r]
  let H := compress (historyAt 0 g)
  let K := prune (tEnd x) H
  change rs g (p.length+1) j=_ ∧ rs (g++[[x]]) (p.length+2) 0=_
  have l : H.getLast?=some a := prune_retained_last _ _ survives
  have mem : a∈historyAt 0 g := compress_mem (List.mem_of_getLast? l)
  obtain ⟨_,rr,e,_,_⟩ := historyAt_mem.1 mem
  have I : a.1.1 < g.length := (List.getElem?_eq_some_iff.1 e).choose
  have R : rowAt g (p.length+1)=r := by simp [g,rowAt]
  have A := (actual_refs_origin g N p.length (by simp [g])).2 j pos (by rw [R,len]; omega)
  dsimp only at A
  rw [full_old_history p r j len] at A
  have N' : NuRegularRows (g++[[x]]) := by
    intro y hy
    rcases List.mem_append.1 hy with m | m
    · exact N y m
    · rw [List.mem_singleton.1 m]; simp
  have B := (actual_refs_origin (g++[[x]]) N' g.length (by simp)).1
  have hK : prune (headArg (g++[[x]]) g.length) (compress (beforeHistory (g++[[x]]) g.length))=K := by
    simp [K,H,headArg,rowAt,headVal,beforeHistory]
  rw [hK] at B
  refine ⟨?_,?_⟩
  · change rs g (p.length+1) j=virtualAt g (origin p.length H)++values H at A
    simpa only [origin,l,Option.map_some,Option.getD_some] using A
  · have C : virtualAt (g++[[x]]) a.1.1=virtualAt g a.1.1 := virtualAt_append (by simp [g]) [[x]] I
    simp only [origin,show K.getLast?=some a from survives,Option.map_some,Option.getD_some,C] at B
    rw [show values K=(values H).filter (fun b => decide (b ≤ tEnd x)) from values_prune _ _] at B
    simpa [g,Nat.add_assoc] using B
end
end LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
#print axioms actual_refs_origin
#print axioms surviving_append
