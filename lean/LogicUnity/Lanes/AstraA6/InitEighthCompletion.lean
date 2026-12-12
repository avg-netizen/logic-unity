import LogicUnity.Lanes.AstraA6.InitTenthEndpoint
import LogicUnity.Lanes.AstraA6.RawCompletionSpans

/-! The move after the seventh-gap singleton run completes a
120-link descending spine. It adds precisely 119 interior entries. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy
set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

def eighthCompletionPrefix (n : ℕ) : Pat := seventhGapFrame n []

private theorem eighth_completion_prefix_exact (n : ℕ) :
    eighthCompletionPrefix n=initEighthBody n++
      ([eighthAnchor]++eighthRefBand n).map (mapRow (sixthGapMap n)) := by
  unfold eighthCompletionPrefix seventhGapFrame initEighthBody eighthRefTail
  simp only [List.map_nil,List.append_nil]
  rw [sixthGapFrame_rows n (seventhFill 0),
    sixthGapFrame_rows n (seventhFill 0++[eighthAnchor]++eighthRefBand n)]
  simp only [List.map_append,List.append_assoc]

theorem eighth_completion_prefix_length (n : ℕ) : (eighthCompletionPrefix n).length=762+7*n := by
  simp only [eighth_completion_prefix_exact,init_eighth_body_length,List.length_append,List.length_map,
    List.length_singleton,eighthRefBand,fixedStemRows_length]
  omega

theorem eighth_completion_prefix_local (n : ℕ) : LocallyStable (eighthCompletionPrefix n) := by
  rw [eighth_completion_prefix_exact,initEighthBody,sixthGapFrame_rows,shifted_seventh_fill]
  apply locals_append_even (locals_append_even (seventh_completion_prefix_local n) (seventh_fill_even n))
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have q : suitable r.1=false := by
    rcases List.mem_append.mp hr with a|b
    · obtain rfl:=List.mem_singleton.mp a
      decide
    · exact init_even_band _ _ _ (by rfl) r b
  simpa only [mapRow,suitable,List.length_map] using q

private theorem eighth_ref_prev : ∀ i : Fin 120,
    fromEnd ((seventhFill 0).getD (i.val+1) ([],0)).1 3=641+i.val := by decide +kernel

private theorem eighth_prev (n i : ℕ) (hi : i<120) (r : Row × ℕ) :
    completionPredecessor (eighthCompletionPrefix n++[r]) (642+6*n+i)=641+6*n+i := by
  let z := (seventhFill 0).getD (i+1) ([],0)
  have bz : fromEnd z.1 3=641+i := eighth_ref_prev ⟨i,hi⟩
  unfold completionPredecessor
  rw [show 642+6*n+i-1=641+6*n+i by omega,
    List.getD_append _ _ _ _ (by rw [eighth_completion_prefix_length]; omega),
    eighth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_eighth_body_length]; omega),
    initEighthBody,sixthGapFrame_rows,List.getD_append_right _ _ _ _ (by
      change (seventhCompletionPrefix n).length≤_; rw [seventh_completion_prefix_length]; omega),
    show (sixthGapFrame n []).length=640+6*n from seventh_completion_prefix_length n,
    show 641+6*n+i-(640+6*n)=i+1 by omega,
    ←(show mapRow (sixthGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (sixthGapMap n)) 3=_
  unfold sixthGapMap fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<517),GapCopy.fromEnd_sh (by decide : (0:ℕ)<641),bz]
  change sixthGapMap n (641+i)=_
  rw [map_six_full n (641+i) (by omega)]
  omega

private def beforeEighthTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,639+5*n,640+5*n,641+6*n,761+6*n,762+6*n,763+7*n,764+7*n]

def eighthCompletedCopy (n : ℕ) : Row × ℕ :=
  ([639+5*n,640+5*n,641+6*n,761+6*n,762+6*n,763+7*n,764+7*n],3)

theorem init_before_eighth_terminal (n : ℕ) :
    tenthRunState n 47=eighthCompletionPrefix n++[(beforeEighthTerminal n,7)] := by
  have E : tenthRunTerm 47=([0,1,2,3,5,6,7,639,640,641,761,762,763,764],7) := by decide
  have lo (x : ℕ) (hx : x<71) : seventhGapMap n x=x := by
    simp [seventhGapMap,sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh,hx,
      show x<135 by omega,show x<263 by omega,show x<391 by omega,show x<517 by omega,
      show x<641 by omega,show x<763 by omega]
  have h5 (x : ℕ) (h₁ : 517≤x) (h₂ : x<641) : seventhGapMap n x=x+5*n := by
    simp only [seventhGapMap,sixthGapMap,Function.comp_apply,sh,
      if_pos (by omega : x<763),if_pos h₂,map_five_full n x h₁]
  have h6 (x : ℕ) (h₁ : 641≤x) (h₂ : x<763) : seventhGapMap n x=x+6*n := by
    simp only [seventhGapMap,Function.comp_apply,sh,if_pos h₂,map_six_full n x h₁]
  have h7 (x : ℕ) (h₁ : 763≤x) : seventhGapMap n x=x+7*n := by
    simp only [seventhGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge h₁),
      map_six_full n (x+n) (by omega)]
    omega
  simp only [tenthRunState,eighthCompletionPrefix,E,beforeEighthTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),h5 639 (by decide) (by decide),h5 640 (by decide) (by decide),
    h6 641 (by decide) (by decide),h6 761 (by decide) (by decide),h6 762 (by decide) (by decide),
    h7 763 (by decide),h7 764 (by decide)]

def initEighthCompleted (n : ℕ) : Pat :=
  let P := eighthCompletionPrefix n
  comp (P++[eighthCompletedCopy n]) (P.length+1) (List.range' (642+6*n) 119).reverse

theorem init_eighth_completion (n : ℕ) :
    Raw.case (tenthRunState n 47)=.M ∧ M (tenthRunState n 47)=some (initEighthCompleted n) := by
  rw [init_before_eighth_terminal]
  let P := eighthCompletionPrefix n
  let t := beforeEighthTerminal n
  let r := eighthCompletedCopy n
  have L : P.length=762+7*n := eighth_completion_prefix_length n
  have select : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    change (eighthCompletionPrefix n).getD 5 ([],0)=_
    rw [eighth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_eighth_body_length]; omega)]
    unfold initEighthBody sixthGapFrame fifthGapFrame fourthGapFrame
    rw [thirdGapFrame_rows,List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 7=some r.1 := by
    simp (disch := omega) [t,r,beforeEighthTerminal,eighthCompletedCopy,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=7) (a:=6)
    (by simp [t,beforeEighthTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,beforeEighthTerminal,fromEnd]) (by simp [t,beforeEighthTerminal,fromEnd]) (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,7)])=some (P++[r]) at cp
  change Raw.case (P++[(t,7)])=.M ∧ M (P++[(t,7)])=some (initEighthCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,beforeEighthTerminal]
  · rw [complete_only_last cp (stable_of_local (eighth_completion_prefix_local n)) (by simp [r,eighthCompletedCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (641+6*n) (761+6*n) (761+6*n)).drop 1).dropLast))=_
    have H := chainXs_span_then_gap (P++[r]) (base:=642+6*n) (lo:=641+6*n)
      (n:=119) (fuel:=761+6*n) (next:=641+6*n) (by omega) (by omega)
      (fun i hi=>by
        rw [show 642+6*n+i+1=642+6*n+(i+1) by omega]
        exact (eighth_prev n (i+1) (by omega) r).trans (by omega))
      (by simpa only [Nat.add_zero] using eighth_prev n 0 (by decide) r)
    rw [show 642+6*n+119=761+6*n by omega] at H
    have T : chainXs (P++[r]) (641+6*n) (761+6*n-119-1) (641+6*n)=[641+6*n] := by
      rw [show 761+6*n-119-1=640+6*n+1 by omega]
      simp [chainXs]
    rw [H,T,completionDescent_eq_range]
    have F : (((List.range' (642+6*n+1) 119).reverse++[642+6*n,641+6*n]).drop 1).dropLast =
        (List.range' (642+6*n) 119).reverse := by
      rw [show (List.range' (642+6*n+1) 119) =
          List.range' (642+6*n+1) 118++[761+6*n] by
        rw [show (119:ℕ)=118+1 by decide,List.range'_concat,Nat.one_mul,
          show 642+6*n+1+118=761+6*n by omega]]
      rw [show (List.range' (642+6*n) 119) =
          (642+6*n)::List.range' (642+6*n+1) 118 by
        rw [show (119:ℕ)=118+1 by decide,List.range'_succ]]
      simp
    rw [F]
    rfl

theorem init_eighth_completed_size (n : ℕ) : (initEighthCompleted n).length=882+7*n := by
  unfold initEighthCompleted comp
  dsimp only
  rw [List.length_insertionSort,List.length_reverse,List.length_range',if_neg (by decide : ¬(119:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,eighth_completion_prefix_length]
  omega

theorem init_positive_child_moves_six_seven_zero (m : ℕ) :
    moves 670 (firstInitPrefix++initChildRows (m+1))=some (initEighthCompleted (2^(m+1)-2)) := by
  have E := init_eighth_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_six_six_nine m) (n:=1) ?_
  simp only [moves,E.1,if_true,E.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_six_seven_zero
