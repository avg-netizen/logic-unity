import LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack

namespace LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
noncomputable section

def partialHistory (g : Grid) (i j : ℕ) : List Event :=
  rowEvents i ((g[i]?.getD []).take (j+2)) ++ historyAt 0 (g.take i)

theorem historyAt_append (n : ℕ) (p q : Grid) :
    historyAt n (p++q)=historyAt (n+p.length) q++historyAt n p := by
  induction p generalizing n with
  | nil => simp [historyAt]
  | cons a p ih =>
    simp only [List.cons_append,historyAt,ih,List.length_cons,List.append_assoc]
    norm_num [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem history_split {g : Grid} {i : ℕ} {r : List O} (e : g[i]?=some r) :
    historyAt 0 g=historyAt (i+1) (g.drop (i+1)) ++ rowEvents i r ++ historyAt 0 (g.take i) := by
  obtain ⟨hi,er⟩ := List.getElem?_eq_some_iff.1 e
  have a : g=(g.take i)++r::g.drop (i+1) := by
    conv_lhs => rw [← List.take_append_drop (i+1) g,List.take_succ_eq_append_getElem hi,er]
    simp
  conv_lhs => rw [a]
  rw [historyAt_append,historyAt]
  simp [List.length_take,min_eq_left hi.le,List.append_assoc]

private theorem rowEvents_take {r : List O} {k j : ℕ} (h : j+1 < r.length) :
    rowEvents k (r.take (j+2)) =
      (((List.range (r.length-1)).take (j+1)).map (fun i => ((k,i),tEnd (r[i]?.getD 0)))).reverse := by
  unfold rowEvents
  simp only [List.length_take,List.take_range]
  have A : min (j+2) r.length=j+2 := min_eq_left (by omega)
  have B : min (j+1) (r.length-1)=j+1 := min_eq_left (by omega)
  rw [A,B,show j+2-1=j+1 by omega]
  congr 1
  apply List.map_congr_left
  intro a ha
  have E := List.mem_range.1 ha
  rw [List.getElem?_take,if_pos (by omega)]

theorem history_partial_split {g : Grid} {a : Event} (h : a∈historyAt 0 g) :
    ∃ newer older, historyAt 0 g=newer++a::older ∧ partialHistory g a.1.1 a.1.2=a::older := by
  rcases a with ⟨⟨i,j⟩,x⟩
  obtain ⟨_,r,hr,w,xr⟩ := historyAt_mem.1 h
  change g[i-0]?=some r at hr
  rw [Nat.sub_zero] at hr
  change j+1 < r.length at w
  change x=tEnd (r[j]?.getD 0) at xr
  subst x
  let f : ℕ → Event := fun k => ((i,k),tEnd (r[k]?.getD 0))
  let front := (List.range j).map f
  let rest := ((List.range (r.length-1)).drop (j+1)).map f
  rw [history_split hr]
  have Eq : rowEvents i r=rest.reverse ++ f j :: front.reverse := by
    unfold rowEvents
    have A : List.range (r.length-1)=((List.range (r.length-1)).take (j+1))++
        (List.range (r.length-1)).drop (j+1) := (List.take_append_drop _ _).symm
    conv_lhs => rw [A,List.take_range,min_eq_left (by omega : j+1  ≤  r.length-1),List.range_succ]
    simp [front,rest,f,List.reverse_append,List.append_assoc]
  have F : rowEvents i (r.take (j+2))=f j :: front.reverse := by
    rw [rowEvents_take w,List.take_range,min_eq_left (by omega : j+1  ≤  r.length-1),List.range_succ]
    simp [f,front,List.reverse_append]
  refine ⟨historyAt (i+1) (g.drop (i+1))++rest.reverse,front.reverse++historyAt 0 (g.take i),?_,?_⟩
  · rw [Eq]
    simp [List.append_assoc,f]
  · change rowEvents i ((g[i]?.getD []).take (j+2))++historyAt 0 (g.take i)=_
    rw [hr]
    change rowEvents i (r.take (j+2))++historyAt 0 (g.take i)=_
    rw [F]
    rfl

private theorem prune_compress_skip {z : O} {a : Event} {newer older : List Event}
    (bad : ∀ b∈newer,z < b.2) (yes : a.2 ≤ z) :
    prune z (compress (newer++a::older))=compress (a::older) := by
  induction newer with
  | nil => simp [compress,prune,yes.not_gt]
  | cons b newer ih =>
    have H := bad b (by simp)
    rw [List.cons_append,compress]
    change List.dropWhile _ (b::prune b.2 (compress (newer++a::older)))=_
    rw [List.dropWhile_cons,if_pos (decide_eq_true H)]
    change prune z (prune b.2 (compress (newer++a::older)))=_
    rw [prunes_compose H.le]
    exact ih (fun x hx => bad x (by simp [hx]))

theorem selected_suffix {g : Grid} {z : O} {a : Event}
    (h : query z (historyAt 0 g)=some a) :
    prune z (compress (historyAt 0 g))=compress (partialHistory g a.1.1 a.1.2) := by
  obtain ⟨A,p,q,E,B⟩ := List.find?_eq_some_iff_append.1 h
  have hm : a∈historyAt 0 g := E ▸ List.mem_append.2 (.inr (by simp))
  obtain ⟨newer,older,S,T⟩ := history_partial_split hm
  have n : query z newer=none := by
    cases v : query z newer with
    | none => rfl
    | some b =>
      have HB : b∈newer := by
        obtain ⟨_,l,r,e,_⟩ := List.find?_eq_some_iff_append.1 v
        exact e ▸ List.mem_append.2 (.inr (by simp))
      have e : b=a := by
        rw [S,query,List.find?_append] at h
        rw [show newer.find? (fun a => decide (a.2  ≤  z))=some b from v] at h
        exact Option.some.inj h
      have H := history_descending g 0
      rw [S] at H
      have K := (List.pairwise_append.1 H).2.2 b HB a (by simp)
      exact (lt_irrefl _ (e ▸ K)).elim
  have Q : ∀ b∈newer,z < b.2 := by
    intro b bm
    exact lt_of_not_ge (fun Q => List.find?_eq_none.1 n b bm (decide_eq_true Q))
  rw [S,T]
  exact prune_compress_skip Q (of_decide_eq_true A)

theorem none_suffix {g : Grid} {z : O} (h : query z (historyAt 0 g)=none) :
    prune z (compress (historyAt 0 g))=[] := by
  have E := (query_is_head z (compress (historyAt 0 g))).symm.trans ((query_compress z _).trans h)
  generalize prune z (compress (historyAt 0 g))=r at E ⊢
  cases r <;> simp_all

private theorem prune_append_all {a : O} {r s : List Event}
    (h : ∀ x∈r,x.2 ≤ a) (hs : ∀ x∈s,x.2 ≤ a) : prune a (r++s)=r++s := by
  have H : ∀ x∈r++s,x.2 ≤ a := fun x hx => (List.mem_append.1 hx).elim (h x) (hs x)
  generalize r++s=u at H ⊢
  cases u with
  | nil => rfl
  | cons x u => simp [prune,(H x (by simp)).not_gt]

private theorem bounded_prune {z : O} {r : List Event}
    (P : r.Pairwise (fun a b => b.2 ≤ a.2)) :
    ∀ a∈prune z r,a.2 ≤ z := by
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
      intro b hb
      exact (List.mem_cons.1 hb).elim (· ▸ L) (fun b => ((List.pairwise_cons.1 P).1 _ b).trans L)

theorem compress_descending_batch {r : List Event} (P : r.Pairwise (fun a b => b.2 ≤ a.2))
    {a : Event} (e : r.getLast?=some a) (old : List Event) :
    compress (r++old)=r++prune a.2 (compress old) := by
  induction r with
  | nil => simp at e
  | cons b r ih =>
    cases r with
    | nil =>
      have eq : a=b := by simpa using e.symm
      subst a
      rfl
    | cons c r =>
      have PP := List.pairwise_cons.1 P
      have E : (c::r).getLast?=some a := by simpa using e
      have aa : a.2 ≤ b.2 := PP.1 a (List.mem_of_getLast? E)
      rw [List.cons_append,compress,ih PP.2 E,prune_append_all PP.1 (fun x hx => ((bounded_prune (compress_sorted old)) x hx).trans aa)]
      rfl

end
end LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
#print axioms historyAt_append
#print axioms history_partial_split
#print axioms selected_suffix
#print axioms none_suffix
#print axioms compress_descending_batch
