import LogicUnity.Lanes.AstraA6.InitSixthRunTrace

/-! The next nontrivial completion follows 124 predecessor
links inside the previous fill and inserts the 123 interior rows. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 18000000

def sixthCompletionPrefix (n : ℕ) : Pat := fifthGapFrame n []

private theorem sixth_completion_prefix_exact (n : ℕ) :
    sixthCompletionPrefix n=initSixthBody n++
      ([sixthAnchor]++sixthRefBand n).map (mapRow (fourthGapMap n)) := by
  unfold sixthCompletionPrefix fifthGapFrame initSixthBody sixthRefTail
  simp only [List.map_nil,List.append_nil]
  rw [fourthGapFrame_rows n (fifthFill 0),
    fourthGapFrame_rows n (fifthFill 0++[sixthAnchor]++sixthRefBand n)]
  simp only [List.map_append,List.append_assoc]

theorem sixth_completion_prefix_length (n : ℕ) : (sixthCompletionPrefix n).length=516+5*n := by
  simp only [sixth_completion_prefix_exact,init_sixth_body_length,List.length_append,List.length_map,
    List.length_singleton,sixthRefBand,fixedStemRows_length]
  omega

private theorem sixth_completion_prefix_local (n : ℕ) : LocallyStable (sixthCompletionPrefix n) := by
  rw [sixth_completion_prefix_exact,initSixthBody,fourthGapFrame_rows,shifted_fifth_fill]
  apply locals_append_even (locals_append_even (fifth_completion_prefix_local n) (fifth_fill_even n))
  intro z hz
  obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hz
  have q : suitable r.1=false := by
    rcases List.mem_append.mp rr with a|b
    · obtain rfl:=List.mem_singleton.mp a
      decide
    · exact init_even_band _ _ _ (by rfl) r b
  simpa only [mapRow,suitable,List.length_map] using q

private theorem sixth_ref_prev : ∀ i : Fin 124,
    fromEnd ((fifthFill 0).getD (i.val+1) ([],0)).1 3=391+i.val := by decide +kernel

private theorem sixth_prev (n i : ℕ) (hi : i<124) (r : Row × ℕ) :
    fromEnd ((sixthCompletionPrefix n++[r]).getD (391+4*n+i) ([],0)).1 3=391+4*n+i := by
  let z := (fifthFill 0).getD (i+1) ([],0)
  have bz : fromEnd z.1 3=391+i := sixth_ref_prev ⟨i,hi⟩
  rw [List.getD_append _ _ _ _ (by rw [sixth_completion_prefix_length]; omega),
    sixth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_sixth_body_length]; omega),
    initSixthBody,fourthGapFrame_rows,List.getD_append_right _ _ _ _ (by
      change (fifthCompletionPrefix n).length≤_; rw [fifth_completion_prefix_length]; omega),
    show (fourthGapFrame n []).length=390+4*n from fifth_completion_prefix_length n,
    show 391+4*n+i-(390+4*n)=i+1 by omega,
    ←(show mapRow (fourthGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (fourthGapMap n)) 3=_
  unfold fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),bz]
  change fourthGapMap n (391+i)=_
  rw [map_four_full n (391+i) (by omega)]
  omega

private theorem consecutive_chain (P : Pat) (z : ℕ)
    (H : ∀ i<124, fromEnd (P.getD (z+i) ([],0)).1 3=z+i)
    (j fuel : ℕ) (hj : j≤124) (hf : j≤fuel) :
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

private def beforeSixthTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,389+3*n,390+3*n,391+4*n,515+4*n,516+4*n,517+5*n,518+5*n]

def sixthCompletedCopy (n : ℕ) : Row × ℕ :=
  ([389+3*n,390+3*n,391+4*n,515+4*n,516+4*n,517+5*n,518+5*n],3)

theorem init_before_sixth_terminal (n : ℕ) :
    sixthRunState n 31=sixthCompletionPrefix n++[(beforeSixthTerminal n,7)] := by
  have E : sixthRunTerm 31=([0,1,2,3,5,6,7,389,390,391,515,516,517,518],7) := by decide
  have lo (x : ℕ) (hx : x<71) : fifthGapMap n x=x := by
    simp [fifthGapMap,fourthGapMap,thirdGapMap,sh,hx,show x<135 by omega,show x<263 by omega,
      show x<391 by omega,show x<517 by omega]
  have h₃ (x : ℕ) (h₁ : 263≤x) (h₂ : x<391) : fifthGapMap n x=x+3*n := by
    simp only [fifthGapMap,fourthGapMap,Function.comp_apply,sh,
      if_pos (by omega : x<517),if_pos h₂,map_three_full n x h₁]
  have h₄ (x : ℕ) (h₁ : 391≤x) (h₂ : x<517) : fifthGapMap n x=x+4*n := by
    simp only [fifthGapMap,Function.comp_apply,sh,if_pos h₂,map_four_full n x h₁]
  have h₅ (x : ℕ) (h₁ : 517≤x) : fifthGapMap n x=x+5*n := by
    simp only [fifthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge h₁),
      map_four_full n (x+n) (by omega)]
    omega
  simp only [sixthRunState,sixthCompletionPrefix,E,beforeSixthTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),h₃ 389 (by decide) (by decide),h₃ 390 (by decide) (by decide),
    h₄ 391 (by decide) (by decide),h₄ 515 (by decide) (by decide),h₄ 516 (by decide) (by decide),
    h₅ 517 (by decide),h₅ 518 (by decide)]

def initSixthCompleted (n : ℕ) : Pat :=
  let P := sixthCompletionPrefix n
  comp (P++[sixthCompletedCopy n]) (P.length+1) (List.range' (392+4*n) 123).reverse

theorem init_sixth_completion (n : ℕ) :
    Raw.case (sixthRunState n 31)=.M ∧ M (sixthRunState n 31)=some (initSixthCompleted n) := by
  rw [init_before_sixth_terminal]
  let P := sixthCompletionPrefix n
  let t := beforeSixthTerminal n
  let r := sixthCompletedCopy n
  have L : P.length=516+5*n := sixth_completion_prefix_length n
  have select : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    change (sixthCompletionPrefix n).getD 5 ([],0)=_
    rw [sixth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_sixth_body_length]; omega)]
    unfold initSixthBody fourthGapFrame
    rw [thirdGapFrame_rows,List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 7=some r.1 := by
    simp (disch := omega) [t,r,beforeSixthTerminal,sixthCompletedCopy,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=7) (a:=6)
    (by simp [t,beforeSixthTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,beforeSixthTerminal,fromEnd]) (by simp [t,beforeSixthTerminal,fromEnd]) (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,7)])=some (P++[r]) at cp
  change Raw.case (P++[(t,7)])=.M ∧ M (P++[(t,7)])=some (initSixthCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,beforeSixthTerminal]
  · rw [complete_only_last cp (stable_of_local (sixth_completion_prefix_local n)) (by simp [r,sixthCompletedCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (391+4*n) (515+4*n) (515+4*n)).drop 1).dropLast))=_
    have chain := consecutive_chain (P++[r]) (391+4*n) (fun i hi=>by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using sixth_prev n i hi r)
      124 (515+4*n) (by decide) (by omega)
    have eq : 391+4*n+124=515+4*n := by omega
    rw [eq] at chain
    rw [chain]
    have entries : (((List.range' (391+4*n) 125).reverse).drop 1).dropLast =
        (List.range' (392+4*n) 123).reverse := by
      rw [show (List.range' (391+4*n) 125) =
          (391+4*n)::(List.range' (392+4*n) 123++[515+4*n]) by
        conv_lhs => rw [List.range'_succ,List.range'_concat]
        simp only [Nat.one_mul,show 391+4*n+1=392+4*n by omega,
          show 392+4*n+123=515+4*n by omega]]
      simp
    rw [entries]
    rfl

theorem init_sixth_completed_size (n : ℕ) : (initSixthCompleted n).length=640+5*n := by
  unfold initSixthCompleted comp
  dsimp only
  rw [List.length_insertionSort,List.length_reverse,List.length_range',if_neg (by decide : ¬(123:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,sixth_completion_prefix_length]
  omega

theorem init_positive_child_moves_three_four_nine (m : ℕ) :
    moves 349 (firstInitPrefix++initChildRows (m+1))=some (initSixthCompleted (2^(m+1)-2)) := by
  have W := init_sixth_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_three_four_eight m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_three_four_nine
