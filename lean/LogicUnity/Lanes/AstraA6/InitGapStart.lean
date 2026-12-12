import LogicUnity.Lanes.AstraA6.InitGapTrace

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def entries : List ℕ := initCompletionEntries.insertionSort (·≤·)

private def suffix (j : ℕ) : Pat :=
  (List.range entries.length).map (fun r =>
    ([0,1,2]++entries.take (r+1)++[68,69,j]++List.range' (j+1) (r+1),3+r+1))++
  [([0,1,2]++entries++[68,69,j]++List.range' (j+1) (entries.length+1),3+entries.length)]

private theorem completion_suffix (k j : ℕ) (hj : (initStemPrefix k).length+1=j) :
    comp (initStemPrefix k++[initCompletionRow j]) ((initStemPrefix k).length+1)
      initCompletionEntries=initStemPrefix k++suffix j := by
  let P := initStemPrefix k
  have len : 0<entries.length := by decide
  have pos : (P++[initCompletionRow j]).length=P.length+1 := by simp
  change comp (P++[initCompletionRow j]) (P.length+1) initCompletionEntries=P++suffix j
  unfold comp
  dsimp only
  change (if entries.length=0 then _ else _) = _
  rw [if_neg (by omega : entries.length≠0),Nat.add_sub_cancel,List.getElem?_append_right le_rfl,
    Nat.sub_self,List.getElem?_cons_zero]
  have gone : (P++[initCompletionRow j]).drop j=[] := List.drop_eq_nil_of_le (pos.trans hj).le
  rw [show P.length+1=j from hj,gone,List.map_nil]
  simp only [List.append_nil,List.take_left',initCompletionRow,suffix,List.append_assoc]
  rfl

private theorem shift_small (k : ℕ) {L : List ℕ} (lo : ∀ x∈L, x<70) :
    L.map (sh 70 k)=L := by
  conv_rhs => rw [←List.map_id L]
  exact List.map_congr_left (fun x hx=> by simp [sh,lo x hx])

private theorem shift_range (k a n : ℕ) (ha : 70≤a) :
    (List.range' a n).map (sh 70 k)=List.range' (a+k) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,
      ih (a+1) (by omega),show a+1+k=a+k+1 by omega]
    simp [sh,show ¬a<70 by omega]

private theorem suffix_shift (k : ℕ) :
    (suffix 70).map (mapRow (sh 70 k))=suffix (70+k) := by
  have E : ∀ x∈entries, x<70 := by decide
  have T (r : ℕ) : (entries.take r).map (sh 70 k)=entries.take r :=
    shift_small k fun x hx => E x (List.mem_of_mem_take hx)
  have S (n : ℕ) : (List.range' 71 n).map (sh 70 k)=List.range' (70+k+1) n := by
    simpa only [show 71+k=70+k+1 by omega] using shift_range k 71 n (by decide)
  simp only [suffix,List.map_append,List.map_map,List.map_singleton,Function.comp_apply,mapRow,
    List.map_cons,List.map_nil,List.append_assoc,List.cons_append,T,shift_small k E,S]
  simp [sh]
  intro r _
  simp [mapRow,List.map_append,T,S,sh]

private theorem suffix_zero_split : suffix 70=initGapTail++[initGapTerm 0] := by decide

theorem init_completion_is_gap_start (m : ℕ) :
    initChildAfterCompletion m=initGapState (2^m-1) 0 := by
  let k := 2^m-1
  change comp (initStemPrefix k++[initCompletionRow (70+k)]) ((initStemPrefix k).length+1)
    initCompletionEntries=_
  have hj : (initStemPrefix k).length+1=70+k := by
    simp only [initStemPrefix,List.length_append,firstInitPrefix_length,fixedStemRows_length]; omega
  rw [completion_suffix k _ hj,←suffix_shift,suffix_zero_split,initGapState,GapCopy.frame,
    firstInitPrefix_length,initGapBand,fixedStemRows_length]
  rfl

theorem init_child_moves_thirtynine (m : ℕ) :
    moves 39 (firstInitPrefix++initChildRows m)=some (initGapState (2^m-1) 31) := by
  have first := init_child_moves_eight m
  rw [init_completion_is_gap_start] at first
  have rest := init_gap_moves (2^m-1) 0 31 (by decide)
  exact moves_append_checked first rest

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_child_moves_thirtynine
