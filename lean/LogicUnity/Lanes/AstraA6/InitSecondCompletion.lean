import LogicUnity.Lanes.AstraA6.InitSecondChain

/-! Exact second completion at the 48th move of each positive init child. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem fold_suitable_completion_stable {P Q : Pat} (st : Stable P) (hpfx : P<+:Q)
    (positions : List ℕ) (upper : ∀ k∈positions, k<P.length ∧ suitable (P.getD k ([],0)).1=true) :
    positions.foldl (fun q k=>fullcomp q (k+1)) Q=Q := by
  obtain ⟨extra,rfl⟩ := hpfx
  induction positions with
  | nil=>rfl
  | cons k ks ih=>
    obtain ⟨kp,fit⟩ := upper k (by simp)
    let r := P[k]
    have R : (P++extra)[k]?=some r := by
      rw [List.getElem?_append_left kp,List.getElem?_eq_getElem kp]
    have fit' : suitable r.1=true := by rwa [List.getD_eq_getElem _ _ kp] at fit
    have triv := st extra r (List.getElem_mem kp) fit'
    rw [List.foldl_cons,fullcomp_triv R triv]
    exact ih (fun i hi=>upper i (List.mem_cons_of_mem _ hi))

private theorem comp_preserves_prefix {P : Pat} (r : Row × ℕ) (T : List ℕ) :
    P <+: comp (P++[r]) (P.length+1) T := by
  unfold comp
  dsimp only
  split
  · exact List.prefix_append ..
  · simp only [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    have len : (P++[r]).take P.length=P := by simp
    rw [len]
    exact (List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))

private theorem complete_only_last {p P : Pat} {r : Row × ℕ}
    (copy : copied p=some (P++[r])) (st : Stable P) (fit : suitable r.1=true) :
    M p=some (fullcomp (P++[r]) (P.length+1)) := by
  rw [M,copy,Option.map_some]
  simp only [List.length_append,List.length_singleton,List.range_succ,List.reverse_append,
    List.reverse_singleton,List.singleton_append,List.filter_cons]
  have last : (P++[r]).getD P.length ([],0)=r := by
    rw [List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  rw [last,fit,if_pos rfl,List.foldl_cons]
  let k := ((chainXs (P++[r]) (r.1.getD (r.2-1) 0) (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast
  have E : fullcomp (P++[r]) (P.length+1)=comp (P++[r]) (P.length+1) k := by
    simp only [fullcomp,Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,k]
  apply congrArg some
  apply fold_suitable_completion_stable st (E.symm ▸ comp_preserves_prefix r k)
  intro j hj
  have pair := List.mem_filter.mp hj
  have jP : j<P.length := List.mem_range.mp (by simpa only [List.mem_reverse] using pair.1)
  have fit := pair.2
  rw [List.getD_append _ _ _ _ jP] at fit
  exact ⟨jP,fit⟩

private def initSecondRow (k : ℕ) : Row × ℕ :=
  ([0,1,2,132+k,133+k,133+2*k,134+2*k],3)

def initSecondState (n : ℕ) : Pat :=
  let P := initCrossReturnPrefix n
  comp (P++[initSecondRow (n+1)]) (P.length+1) (initSecondEntries (n+1))

theorem initSecondState_raw (n : ℕ) :
    initSecondState n =
      comp (initCrossReturnPrefix n++
        [([0,1,2,132+(n+1),133+(n+1),133+2*(n+1),134+2*(n+1)],3)])
        ((initCrossReturnPrefix n).length+1) (initSecondEntries (n+1)) := rfl

private theorem cross_body_prefix (n : ℕ) : initCrossBody (n+1) <+: initCrossReturnPrefix n := by
  unfold initCrossReturnPrefix
  exact (List.prefix_append ..).trans (List.prefix_append ..)

theorem init_second_completion (n : ℕ) :
    Raw.case (initCrossReturnState n [3,5,6,7])=.M ∧
      M (initCrossReturnState n [3,5,6,7])=some (initSecondState n) := by
  let k := n+1
  let P := initCrossReturnPrefix n
  let t : Row := [3,5,6,7,132+k,133+k,133+2*k,134+2*k]
  let r := initSecondRow k
  have L : P.length=132+2*k := init_cross_return_prefix_length n
  have ht : firstInitPrefix <+: P := by
    have hC : firstInitPrefix <+: initCrossBody k := by
      unfold initCrossBody GapCopy.frame
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact hC.trans (cross_body_prefix n)
  have sel : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    obtain ⟨Q,hQ⟩ := ht
    rw [←hQ,List.getD_append _ _ _ _ (by decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 4=some r.1 := by
    simp (disch := omega) [t,r,initSecondRow,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := GapCopy.copied_one (P:=P) (t:=t) (s:=r.1) (l:=4) (a:=6)
    (by simp [t]) (by omega) (by decide) (by omega)
    (by simp [t,fromEnd]) (by simp [t,fromEnd]) (by rw [sel]; exact app)
  rw [sel] at cp
  change copied (P++[(t,4)])=some (P++[r]) at cp
  change Raw.case (P++[(t,4)])=.M ∧ M (P++[(t,4)])=some (initSecondState n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t]
  · rw [complete_only_last cp (init_cross_prefix_stable n) (by simp [r,initSecondRow,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) 2 (132+k) (132+k)).drop 1).dropLast))=_
    obtain ⟨Q,hQ⟩ := cross_body_prefix n
    change initCrossBody k++Q=P at hQ
    rw [←hQ,List.append_assoc,init_second_completion_chain,←List.append_assoc,hQ]
    rfl

theorem init_second_size (n : ℕ) :
    (initSecondState n).length=260+2*(n+1) := by
  let P := initCrossReturnPrefix n
  let r := initSecondRow (n+1)
  have L : P.length=132+2*(n+1) := init_cross_return_prefix_length n
  change (comp (P++[r]) (P.length+1) (initSecondEntries (n+1))).length=_
  unfold comp
  dsimp only
  rw [List.length_insertionSort,init_second_entries_length,if_neg (by decide : ¬(127:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton]
  omega

theorem init_positive_child_moves_fortyeight (m : ℕ) :
    moves 48 (firstInitPrefix++initChildRows (m+1))=some (initSecondState (2^(m+1)-2)) := by
  have W := init_second_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_fortyseven m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

theorem init_rank_iff_second_completed_children {α : Ordinal.{0}} :
    HasRankRaw Named.init α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m, HasRankRaw (initSecondState (2^(m+1)-2)) (f m)) ∧ α=⨆ m, f m := by
  rw [init_rank_iff_stem_children]
  simp only [init_moves_iff (init_positive_child_moves_fortyeight _)]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_rank_iff_second_completed_children
