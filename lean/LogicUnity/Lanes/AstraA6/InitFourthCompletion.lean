import LogicUnity.Lanes.AstraA6.InitThirdFillTrace

/-! The next completion has exactly two inserted entries. Its
three predecessor links lie entirely in the completed third chart. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private def beforeFourthTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,8,327+3*n,328+3*n,329+3*n,383+3*n,384+3*n,387+3*n,388+3*n,389+3*n]

private def fourthCopiedRow (n : ℕ) : Row × ℕ :=
  ([383+3*n,384+3*n,387+3*n,388+3*n,389+3*n],2)

def fourthPrefix (n : ℕ) : Pat := thirdGapBody n++thirdFill n

theorem fourthPrefix_length (n : ℕ) : (fourthPrefix n).length=387+3*n := by
  simp [fourthPrefix,third_gap_body_length,thirdFill]; omega

private theorem fourthPrefix_stable (n : ℕ) : Stable (fourthPrefix n) :=
  stable_of_local (locals_append_even (third_body_local n) (third_fill_even n))

theorem init_before_fourth_terminal (n : ℕ) :
    initThirdFillState n 46=fourthPrefix n++[(beforeFourthTerminal n,8)] := by
  have frame : thirdGapFrame n (thirdFill 0)=fourthPrefix n := by
    rw [thirdGapFrame_rows]
    have H := init_third_completed_frame n
    rw [init_third_completed_rows,thirdGapFrame_rows,shifted_third_terminal] at H
    exact List.append_cancel_right H.symm
  have ref : fillTerm 46=([0,1,2,3,5,6,7,8,327,328,329,383,384,387,388,389],8) := by decide
  have lo (x : ℕ) (hx : x<71) : thirdGapMap n x=x := by
    simp [thirdGapMap,sh,hx,show x<135 by omega,show x<263 by omega]
  simp only [initThirdFillState,frame,ref,beforeFourthTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),lo 8 (by decide),
    map_three_full n 327 (by decide),map_three_full n 328 (by decide),map_three_full n 329 (by decide),
    map_three_full n 383 (by decide),map_three_full n 384 (by decide),map_three_full n 387 (by decide),
    map_three_full n 388 (by decide),map_three_full n 389 (by decide)]

def initFourthState (n : ℕ) : Pat :=
  let P := fourthPrefix n
  comp (P++[fourthCopiedRow n]) (P.length+1) [386+3*n,385+3*n]

private theorem fourth_prev (n i : ℕ) (il : 2 ≤ i) (ih : i < 125) (r : Row × ℕ) :
    fromEnd ((fourthPrefix n++[r]).getD (262+3*n+i) ([],0)).1 3=262+3*n+i := by
  rw [List.getD_append _ _ _ _ (by rw [fourthPrefix_length]; omega),fourthPrefix,
    List.getD_append_right _ _ _ _ (by rw [third_gap_body_length]; omega),
    third_gap_body_length,Nat.add_sub_cancel_left]
  exact third_fill_prev n i il ih

theorem init_fourth_completion (n : ℕ) :
    Raw.case (initThirdFillState n 46)=.M ∧ M (initThirdFillState n 46)=some (initFourthState n) := by
  rw [init_before_fourth_terminal]
  let P := fourthPrefix n
  let t := beforeFourthTerminal n
  let r := fourthCopiedRow n
  have L : P.length=387+3*n := fourthPrefix_length n
  have select : P.getD 6 ([],0)=([3,5,6,7,8],2) := by
    change (thirdGapBody n++thirdFill n).getD 6 ([],0)=_
    rw [List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([3,5,6,7,8] : Row) t 8=some r.1 := by
    simp (disch := omega) [t,r,beforeFourthTerminal,fourthCopiedRow,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=8) (a:=7)
    (by simp [t,beforeFourthTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,beforeFourthTerminal,fromEnd]) (by simp [t,beforeFourthTerminal,fromEnd])
    (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,8)])=some (P++[r]) at cp
  change Raw.case (P++[(t,8)])=.M ∧ M (P++[(t,8)])=some (initFourthState n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,beforeFourthTerminal]
  · rw [complete_only_last cp (fourthPrefix_stable n) (by simp [r,fourthCopiedRow,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (384+3*n) (387+3*n) (387+3*n)).drop 1).dropLast))=_
    have h1 : fromEnd ((P++[r]).getD (387+3*n-1) ([],0)).1 3=386+3*n := by
      simpa only [show 387+3*n-1=262+3*n+124 by omega,show 262+3*n+124=386+3*n by omega] using
        fourth_prev n 124 (by decide) (by decide) r
    have h2 : fromEnd ((P++[r]).getD (386+3*n-1) ([],0)).1 3=385+3*n := by
      simpa only [show 386+3*n-1=262+3*n+123 by omega,show 262+3*n+123=385+3*n by omega] using
        fourth_prev n 123 (by decide) (by decide) r
    have h3 : fromEnd ((P++[r]).getD (385+3*n-1) ([],0)).1 3=384+3*n := by
      simpa only [show 385+3*n-1=262+3*n+122 by omega,show 262+3*n+122=384+3*n by omega] using
        fourth_prev n 122 (by decide) (by decide) r
    have chain : chainXs (P++[r]) (384+3*n) (387+3*n) (387+3*n) =
        [387+3*n,386+3*n,385+3*n,384+3*n] := by
      conv_lhs => arg 3; rw [show 387+3*n=(384+3*n)+1+1+1 by omega]
      rw [chainXs,if_pos (by omega),h1,chainXs,if_pos (by omega),h2,chainXs,if_pos (by omega),h3,
        chainXs_stop _ (lt_irrefl _)]
    rw [chain]
    rfl

theorem init_fourth_size (n : ℕ) : (initFourthState n).length=390+3*n := by
  unfold initFourthState comp
  dsimp only
  simp only [List.length_insertionSort,List.length_cons,List.length_nil]
  rw [if_neg (by decide : ¬(2:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,fourthPrefix_length]
  omega

theorem init_positive_child_moves_onefourfour (m : ℕ) :
    moves 144 (firstInitPrefix++initChildRows (m+1))=some (initFourthState (2^(m+1)-2)) := by
  have W := init_fourth_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_onefourthree m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_onefourfour
