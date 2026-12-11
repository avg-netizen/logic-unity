import LogicUnity.Lanes.AstraA6.InitFifthRunTrace

/-! An exact length-126 predecessor chain in the third filled chart
initiates the next 125-row completion, for every extra width. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def fifthCompletionPrefix (n : ℕ) : Pat := fourthGapFrame n []

private theorem fifth_completion_prefix_exact (n : ℕ) :
    fifthCompletionPrefix n=initFifthBody n++
      ([fifthAnchor]++fifthRefBand n).map (mapRow (thirdGapMap n)) := by
  simp only [fifthCompletionPrefix,fourthGapFrame,initFifthBody,thirdGapFrame_rows,fifthRefTail,
    List.map_nil,List.append_nil,List.map_append,List.append_assoc]

private theorem fifth_completion_prefix_length (n : ℕ) : (fifthCompletionPrefix n).length=390+4*n := by
  simp only [fifth_completion_prefix_exact,init_fifth_body_length,List.length_append,List.length_map,
    List.length_singleton,fifthRefBand,fixedStemRows_length]
  omega

private theorem fifth_completion_prefix_local (n : ℕ) : LocallyStable (fifthCompletionPrefix n) := by
  rw [fifth_completion_prefix_exact,initFifthBody,thirdGapFrame_rows,fourthRefTail,List.map_append,←List.append_assoc]
  have F : (thirdFill 0).map (mapRow (thirdGapMap n))=thirdFill n := by
    have T := init_third_completed_frame n
    rw [init_third_completed_rows,thirdGapFrame_rows,shifted_third_terminal] at T
    exact List.append_cancel_left (List.append_cancel_right T).symm
  rw [F]
  have funEven {X : Pat} (E : ∀ r∈X,suitable r.1=false) :
      ∀ z∈X.map (mapRow (thirdGapMap n)),suitable z.1=false := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    simpa only [mapRow,suitable,List.length_map] using E r hr
  apply locals_append_even
  · exact locals_append_even (locals_append_even (third_body_local n) (third_fill_even n))
      (funEven (by decide : ∀ r∈fourthAddedRows,suitable r.1=false))
  · apply funEven
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · obtain rfl := List.mem_singleton.mp hz
      decide
    · exact init_even_band _ _ _ (by rfl) z hz

private theorem fifth_ref_prev : ∀ i : Fin 126,
    fromEnd (fourthRefTail.getD (i.val+1) ([],0)).1 3=263+i.val := by decide +kernel

private theorem fifth_prev (n i : ℕ) (hi : i<126) (r : Row × ℕ) :
    fromEnd ((fifthCompletionPrefix n++[r]).getD (263+3*n+i) ([],0)).1 3=263+3*n+i := by
  let z := fourthRefTail.getD (i+1) ([],0)
  have bz : fromEnd z.1 3=263+i := fifth_ref_prev ⟨i,hi⟩
  rw [List.getD_append _ _ _ _ (by rw [fifth_completion_prefix_length]; omega),
    fifth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_fifth_body_length]; omega),
    initFifthBody,thirdGapFrame_rows,List.getD_append_right _ _ _ _ (by rw [third_gap_body_length]; omega),
    third_gap_body_length,show 263+3*n+i-(262+3*n)=i+1 by omega,
    ←(show mapRow (thirdGapMap n) ([],0)=([],0) from rfl),List.getD_map]
  change fromEnd (z.1.map (thirdGapMap n)) 3=_
  unfold thirdGapMap
  rw [←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),
    GapCopy.fromEnd_sh (by decide : (0:ℕ)<135),GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),bz]
  change thirdGapMap n (263+i)=_
  rw [map_three_full n (263+i) (by omega)]
  omega

private theorem consecutive_chain (P : Pat) (z : ℕ)
    (H : ∀ i<126, fromEnd (P.getD (z+i) ([],0)).1 3=z+i)
    (j fuel : ℕ) (hj : j≤126) (hf : j≤fuel) :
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


private def beforeFifthTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,261+2*n,262+2*n,263+3*n,389+3*n,390+3*n,391+4*n,392+4*n]

def fifthCompletedCopy (n : ℕ) : Row × ℕ :=
  ([261+2*n,262+2*n,263+3*n,389+3*n,390+3*n,391+4*n,392+4*n],3)

theorem init_before_fifth_terminal (n : ℕ) :
    fifthRunState n 23=fifthCompletionPrefix n++[(beforeFifthTerminal n,7)] := by
  have E : fifthRunTerm 23=([0,1,2,3,5,6,7,261,262,263,389,390,391,392],7) := by decide
  have lo (x : ℕ) (hx : x<71) : fourthGapMap n x=x := by
    simp [fourthGapMap,thirdGapMap,sh,hx,show x<135 by omega,show x<263 by omega,show x<391 by omega]
  have mid (x : ℕ) (h₁ : 135≤x) (h₂ : x<263) : fourthGapMap n x=x+2*n := by
    simp only [fourthGapMap,thirdGapMap,Function.comp_apply,sh,if_pos (by omega : x<391),if_pos h₂,
      if_neg (show ¬x<135 by omega),if_neg (show ¬x+n<71 by omega)]
    omega
  have h₃ (x : ℕ) (h₁ : 263≤x) (h₂ : x<391) : fourthGapMap n x=x+3*n := by
    simp only [fourthGapMap,Function.comp_apply,sh,if_pos h₂,map_three_full n x h₁]
  have h₄ (x : ℕ) (h₁ : 391≤x) : fourthGapMap n x=x+4*n := by
    simp only [fourthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge h₁),
      map_three_full n (x+n) (by omega)]
    omega
  simp only [fifthRunState,fifthCompletionPrefix,E,beforeFifthTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),mid 261 (by decide) (by decide),mid 262 (by decide) (by decide),
    h₃ 263 (by decide) (by decide),h₃ 389 (by decide) (by decide),h₃ 390 (by decide) (by decide),
    h₄ 391 (by decide),h₄ 392 (by decide)]

def initFifthCompleted (n : ℕ) : Pat :=
  let P := fifthCompletionPrefix n
  comp (P++[fifthCompletedCopy n]) (P.length+1) (List.range' (264+3*n) 125).reverse

theorem init_fifth_completion (n : ℕ) :
    Raw.case (fifthRunState n 23)=.M ∧ M (fifthRunState n 23)=some (initFifthCompleted n) := by
  rw [init_before_fifth_terminal]
  let P := fifthCompletionPrefix n
  let t := beforeFifthTerminal n
  let r := fifthCompletedCopy n
  have L : P.length=390+4*n := fifth_completion_prefix_length n
  have select : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    change (fifthCompletionPrefix n).getD 5 ([],0)=_
    rw [fifth_completion_prefix_exact,List.getD_append _ _ _ _ (by rw [init_fifth_body_length]; omega),
      initFifthBody,thirdGapFrame_rows,List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
    unfold thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 7=some r.1 := by
    simp (disch := omega) [t,r,beforeFifthTerminal,fifthCompletedCopy,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=7) (a:=6)
    (by simp [t,beforeFifthTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,beforeFifthTerminal,fromEnd]) (by simp [t,beforeFifthTerminal,fromEnd]) (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,7)])=some (P++[r]) at cp
  change Raw.case (P++[(t,7)])=.M ∧ M (P++[(t,7)])=some (initFifthCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,beforeFifthTerminal]
  · rw [complete_only_last cp (stable_of_local (fifth_completion_prefix_local n)) (by simp [r,fifthCompletedCopy,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (263+3*n) (389+3*n) (389+3*n)).drop 1).dropLast))=_
    have chain := consecutive_chain (P++[r]) (263+3*n) (fun i hi=>by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using fifth_prev n i hi r)
      126 (389+3*n) (by decide) (by omega)
    have eq : 263+3*n+126=389+3*n := by omega
    rw [eq] at chain
    rw [chain]
    have entries : (((List.range' (263+3*n) 127).reverse).drop 1).dropLast =
        (List.range' (264+3*n) 125).reverse := by
      rw [show (List.range' (263+3*n) 127) =
          (263+3*n)::(List.range' (264+3*n) 125++[389+3*n]) by
        conv_lhs => rw [List.range'_succ,List.range'_concat]
        simp only [Nat.one_mul,show 263+3*n+1=264+3*n by omega,
          show 264+3*n+125=389+3*n by omega]]
      simp
    rw [entries]
    rfl

theorem init_fifth_completed_size (n : ℕ) : (initFifthCompleted n).length=516+4*n := by
  unfold initFifthCompleted comp
  dsimp only
  rw [List.length_insertionSort,List.length_reverse,List.length_range',if_neg (by decide : ¬(125:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,fifth_completion_prefix_length]
  omega

theorem init_positive_child_moves_two_five_six (m : ℕ) :
    moves 256 (firstInitPrefix++initChildRows (m+1))=some (initFifthCompleted (2^(m+1)-2)) := by
  have W := init_fifth_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_two_five_five m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_two_five_six
