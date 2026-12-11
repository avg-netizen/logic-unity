import LogicUnity.Lanes.AstraA6.InitEighthRangeTrace

/-! The next nontrivial completion follows 122 predecessor
links inside the previous fill and inserts the 121 interior rows. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

def seventhCompletionPrefix (n : ℕ) : Pat := sixthGapFrame n []

private theorem seventh_completion_prefix_exact (n : ℕ) :
    seventhCompletionPrefix n=initSeventhBody n++
      ([seventhAnchor]++seventhRefBand n).map (mapRow (fifthGapMap n)) := by
  unfold seventhCompletionPrefix sixthGapFrame initSeventhBody seventhRefTail
  simp only [List.map_nil,List.append_nil]
  rw [fifthGapFrame_rows n (sixthFill 0),
    fifthGapFrame_rows n (sixthFill 0++[seventhAnchor]++seventhRefBand n)]
  simp only [List.map_append,List.append_assoc]

theorem seventh_completion_prefix_length (n : ℕ) : (seventhCompletionPrefix n).length=640+6*n := by
  simp only [seventh_completion_prefix_exact,init_seventh_body_length,List.length_append,List.length_map,
    List.length_singleton,seventhRefBand,fixedStemRows_length]
  omega

private theorem old_prefix_local (n : ℕ) : LocallyStable (sixthCompletionPrefix n) := by
  have E : sixthCompletionPrefix n=initSixthBody n++
      ([sixthAnchor]++sixthRefBand n).map (mapRow (fourthGapMap n)) := by
    unfold sixthCompletionPrefix fifthGapFrame initSixthBody sixthRefTail
    simp only [List.map_nil,List.append_nil]
    rw [fourthGapFrame_rows n (fifthFill 0),
      fourthGapFrame_rows n (fifthFill 0++[sixthAnchor]++sixthRefBand n)]
    simp only [List.map_append,List.append_assoc]
  rw [E,initSixthBody,fourthGapFrame_rows,shifted_fifth_fill]
  apply locals_append_even (locals_append_even (fifth_completion_prefix_local n) (fifth_fill_even n))
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have q : suitable r.1=false := by
    rcases List.mem_append.mp hr with a|b
    · obtain rfl:=List.mem_singleton.mp a
      decide
    · exact init_even_band _ _ _ (by rfl) r b
  simpa only [mapRow,suitable,List.length_map] using q

theorem seventh_completion_prefix_local (n : ℕ) : LocallyStable (seventhCompletionPrefix n) := by
  rw [seventh_completion_prefix_exact,initSeventhBody,fifthGapFrame_rows,shifted_sixth_fill]
  apply locals_append_even (locals_append_even (old_prefix_local n) (sixth_fill_even n))
  intro z hz
  obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hz
  have q : suitable r.1=false := by
    rcases List.mem_append.mp rr with a|b
    · obtain rfl:=List.mem_singleton.mp a
      decide
    · exact init_even_band _ _ _ (by rfl) r b
  simpa only [mapRow,suitable,List.length_map] using q

private theorem seventh_ref_prev : ∀ i : Fin 122,
    fromEnd ((sixthFill 0).getD (i.val+1) ([],0)).1 3=517+i.val := by decide +kernel

private theorem seventh_prev (n i : ℕ) (hi : i<122) (r : Row × ℕ) :
    fromEnd ((seventhCompletionPrefix n++[r]).getD (517+5*n+i) ([],0)).1 3=517+5*n+i := by
  let z := (sixthFill 0).getD (i+1) ([],0)
  have bz : fromEnd z.1 3=517+i := seventh_ref_prev ⟨i,hi⟩
  rw [List.getD_append _ _ _ _ (by rw [seventh_completion_prefix_length]; omega),
    seventh_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_seventh_body_length]; omega),
    initSeventhBody,fifthGapFrame_rows,List.getD_append_right _ _ _ _ (by
      change (sixthCompletionPrefix n).length≤_; rw [sixth_completion_prefix_length]; omega),
    show (fifthGapFrame n []).length=516+5*n from sixth_completion_prefix_length n,
    show 517+5*n+i-(516+5*n)=i+1 by omega,
    ←(show mapRow (fifthGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (fifthGapMap n)) 3=_
  unfold fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),GapCopy.fromEnd_sh (by decide : (0:ℕ)<517),bz]
  change fifthGapMap n (517+i)=_
  rw [map_five_full n (517+i) (by omega)]
  omega

private theorem consecutive_chain (P : Pat) (z : ℕ)
    (H : ∀ i<122, fromEnd (P.getD (z+i) ([],0)).1 3=z+i)
    (j fuel : ℕ) (hj : j≤122) (hf : j≤fuel) :
    chainXs P z fuel (z+j)=(List.range' z (j+1)).reverse := by
  induction j generalizing fuel with
  | zero => cases fuel <;> simp [chainXs]
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [chainXs,if_pos (by omega : z<z+(j+1)),show z+(j+1)-1=z+j by omega,H j (by omega),
        ih fuel (by omega) (by omega)]
      conv_rhs => rw [List.range'_concat]
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,Nat.one_mul]

private def beforeSeventhTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,515+4*n,516+4*n,517+5*n,639+5*n,640+5*n,641+6*n,642+6*n]

def seventhCompletedCopy (n : ℕ) : Row × ℕ :=
  ([515+4*n,516+4*n,517+5*n,639+5*n,640+5*n,641+6*n,642+6*n],3)

theorem init_before_seventh_terminal (n : ℕ) :
    eighthRunState n 39=seventhCompletionPrefix n++[(beforeSeventhTerminal n,7)] := by
  have E : eighthRunTerm 39=([0,1,2,3,5,6,7,515,516,517,639,640,641,642],7) := by decide
  have lo (x : ℕ) (hx : x<71) : sixthGapMap n x=x := by
    simp [sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh,hx,show x<135 by omega,show x<263 by omega,
      show x<391 by omega,show x<517 by omega,show x<641 by omega]
  have h4 (x : ℕ) (h₁ : 391≤x) (h₂ : x<517) : sixthGapMap n x=x+4*n := by
    simp only [sixthGapMap,fifthGapMap,Function.comp_apply,sh,
      if_pos (by omega : x<641),if_pos h₂,map_four_full n x h₁]
  have h5 (x : ℕ) (h₁ : 517≤x) (h₂ : x<641) : sixthGapMap n x=x+5*n := by
    simp only [sixthGapMap,Function.comp_apply,sh,if_pos h₂,map_five_full n x h₁]
  have h6 (x : ℕ) (h₁ : 641≤x) : sixthGapMap n x=x+6*n := by
    simp only [sixthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge h₁),map_five_full n (x+n) (by omega)]
    omega
  simp only [eighthRunState,seventhCompletionPrefix,E,beforeSeventhTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),h4 515 (by decide) (by decide),h4 516 (by decide) (by decide),
    h5 517 (by decide) (by decide),h5 639 (by decide) (by decide),h5 640 (by decide) (by decide),
    h6 641 (by decide),h6 642 (by decide)]

def initSeventhCompleted (n : ℕ) : Pat :=
  let P := seventhCompletionPrefix n
  comp (P++[seventhCompletedCopy n]) (P.length+1) (List.range' (518+5*n) 121).reverse

theorem init_seventh_completion (n : ℕ) :
    Raw.case (eighthRunState n 39)=.M ∧ M (eighthRunState n 39)=some (initSeventhCompleted n) := by
  rw [init_before_seventh_terminal]
  let P := seventhCompletionPrefix n
  let t := beforeSeventhTerminal n
  let r := seventhCompletedCopy n
  have L : P.length=640+6*n := seventh_completion_prefix_length n
  have select : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    change (seventhCompletionPrefix n).getD 5 ([],0)=_
    rw [seventh_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_seventh_body_length]; omega)]
    unfold initSeventhBody fifthGapFrame fourthGapFrame
    rw [thirdGapFrame_rows,List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 7=some r.1 := by
    simp (disch := omega) [t,r,beforeSeventhTerminal,seventhCompletedCopy,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=7) (a:=6)
    (by simp [t,beforeSeventhTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,beforeSeventhTerminal,fromEnd]) (by simp [t,beforeSeventhTerminal,fromEnd]) (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,7)])=some (P++[r]) at cp
  change Raw.case (P++[(t,7)])=.M ∧ M (P++[(t,7)])=some (initSeventhCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,beforeSeventhTerminal]
  · rw [complete_only_last cp (stable_of_local (seventh_completion_prefix_local n)) (by simp [r,seventhCompletedCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (517+5*n) (639+5*n) (639+5*n)).drop 1).dropLast))=_
    have chain := consecutive_chain (P++[r]) (517+5*n) (fun i hi=>by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seventh_prev n i hi r)
      122 (639+5*n) (by decide) (by omega)
    have eq : 517+5*n+122=639+5*n := by omega
    rw [eq] at chain
    rw [chain]
    have entries : (((List.range' (517+5*n) 123).reverse).drop 1).dropLast =
        (List.range' (518+5*n) 121).reverse := by
      rw [show (List.range' (517+5*n) 123) =
          (517+5*n)::(List.range' (518+5*n) 121++[639+5*n]) by
        conv_lhs => rw [List.range'_succ,List.range'_concat]
        simp only [Nat.one_mul,show 517+5*n+1=518+5*n by omega,
          show 518+5*n+121=639+5*n by omega]]
      simp
    rw [entries]
    rfl

theorem init_seventh_completed_size (n : ℕ) : (initSeventhCompleted n).length=762+6*n := by
  unfold initSeventhCompleted comp
  dsimp only
  rw [List.length_insertionSort,List.length_reverse,List.length_range',if_neg (by decide : ¬(121:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,seventh_completion_prefix_length]
  omega

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_seventh_completion
