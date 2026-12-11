import LogicUnity.Lanes.AstraA6.InitThreeGapTrace

/-! The third full completion uses the entire second high chart:
its 125 inserted rows are independent of the three band lengths. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private theorem middle_body_length : twoGapBody.length=127 := by decide

theorem third_gap_body_length (n : ℕ) : (thirdGapBody n).length=262+3*n := by
  have mid : twoGapMiddle.length=64 := by decide
  simp only [thirdGapBody,twoGapFrame,frame,List.length_append,List.length_map,
    twoGapLow_length,mid,middle_body_length,List.length_singleton,
    thirdGapBand,twoGapUpperBand,twoGapLowerBand,fixedStemRows_length]
  omega

private theorem third_body_local (n : ℕ) : LocallyStable (thirdGapBody n) := by
  let U := twoGapLow++twoGapMiddle
  let B := twoGapBody++[thirdGapAnchor]++thirdGapBand n
  have e : U++B=thirdGapRef++thirdGapBand n := by
    simp only [U,B,thirdGapRef,List.append_assoc]
  have base : LocallyStable (thirdGapRef++thirdGapBand n) :=
    locals_append_even
      (by decide : ∀ z∈thirdGapRef, suitable z.1=true → Local thirdGapRef z)
      (fun z hz=>init_even_band _ _ _ (by rfl) z hz)
  have upper : LocallyStable ((U++twoGapUpperBand n)++B.map (mapRow (sh 135 n))) :=
    by
      have H := certify_shift_append (U:=U) (D:=twoGapUpperBand n) (B:=B) (h:=135)
        (by change (twoGapLow++twoGapMiddle).length+1=135; rw [twoGapMid_length])
        (locals_append_even
          (by decide : ∀ z∈twoGapLow++twoGapMiddle, suitable z.1=true → Local (twoGapLow++twoGapMiddle) z)
          (fun z hz=>init_even_band [64,65,66,67,133,134] 135 n (by rfl) z hz)) (e ▸ base)
      simpa only [twoGapUpperBand,fixedStemRows_length] using H
  have low := certify_shift_append (U:=twoGapLow) (D:=twoGapLowerBand n)
    (B:=twoGapMiddle++twoGapUpperBand n++B.map (mapRow (sh 135 n)))
    (by rw [twoGapLow_length])
    (locals_append_even
      (by decide : ∀ z∈twoGapLow, suitable z.1=true → Local twoGapLow z)
      (fun z hz=>init_even_band _ _ _ (by rfl) z hz))
    (by simpa only [U,List.append_assoc] using upper)
  simpa only [thirdGapBody,twoGapFrame,frame,B,twoGapLow_length,twoGapLowerBand,fixedStemRows_length] using low

private theorem second_chart_prev : ∀ i : Fin 126,
    fromEnd (twoGapBody.getD (i.val+1) ([],0)).1 3=i.val+135 := by decide

private theorem third_prev (n i : ℕ) (hi : i<126) (r : Row × ℕ) :
    fromEnd ((thirdGapBody n++[r]).getD (135+i+2*n) ([],0)).1 3=i+135+2*n := by
  let z := twoGapBody.getD (i+1) ([],0)
  have base : fromEnd z.1 3=i+135 := second_chart_prev ⟨i,hi⟩
  have mid : twoGapMiddle.length=64 := by decide
  have E (x : ℕ) (hx : 135≤x) : sh 71 n (sh 135 n x)=x+2*n := by
    simp only [sh,if_neg (show ¬(x<135) by omega),if_neg (show ¬(x+n<71) by omega)]
    omega
  rw [List.getD_append _ _ _ _ (by rw [third_gap_body_length]; omega)]
  let U := twoGapLow++twoGapLowerBand n
  let D := twoGapMiddle++twoGapUpperBand n
  let B := twoGapBody++[thirdGapAnchor]++thirdGapBand n
  have u : U.length=70+n := by simp [U,twoGapLow_length,twoGapLowerBand,fixedStemRows_length]
  have d : D.length=64+n := by simp [D,mid,twoGapUpperBand,fixedStemRows_length]
  have Lu : U.length≤135+i+2*n := by rw [u]; omega
  have Ld : D.length≤135+i+2*n-U.length := by rw [u,d]; omega
  have idx : 135+i+2*n-U.length-D.length=i+1 := by rw [u,d]; omega
  change fromEnd ((U++(D++B.map (mapRow (sh 135 n))).map
      (mapRow (sh (twoGapLow.length+1) (twoGapLowerBand n).length))).getD (135+i+2*n) ([],0)).1 3=_
  rw [twoGapLow_length,show (70:ℕ)+1=71 from rfl,
    show (twoGapLowerBand n).length=n by simp [twoGapLowerBand,fixedStemRows_length]]
  rw [List.getD_append_right _ _ _ _ Lu,
    ←(show (mapRow (sh 71 n) ([],0))=([],0) from rfl),List.getD_map,
    List.getD_append_right _ _ _ _ Ld,idx,
    ←(show (mapRow (sh 135 n) ([],0))=([],0) from rfl),List.getD_map]
  change (fromEnd (mapRow (sh 71 n) (mapRow (sh 135 n) ((twoGapBody++[thirdGapAnchor]++thirdGapBand n).getD
    (i+1) ([],0)))).1 3=i+135+2*n)
  have lo : i+1<twoGapBody.length := by rw [middle_body_length]; omega
  rw [List.getD_append _ _ _ _ (by simp [middle_body_length]; omega),List.getD_append _ _ _ _ lo]
  change fromEnd ((z.1.map (sh 135 n)).map (sh 71 n)) 3=i+135+2*n
  rw [fromEnd_sh (by decide : 0<71),fromEnd_sh (by decide : 0<135),base]
  exact E _ (by omega)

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

private def thirdTerminal (n : ℕ) : Row :=
  [0,1,2,3,5,6,7,133+n,134+n,135+2*n,261+2*n,262+2*n,263+3*n,264+3*n]

private def thirdCopyRow (n : ℕ) : Row × ℕ :=
  ([133+n,134+n,135+2*n,261+2*n,262+2*n,263+3*n,264+3*n],3)

theorem init_third_exact_terminal (n : ℕ) :
    thirdGapState n 15=thirdGapBody n++[(thirdTerminal n,7)] := by
  have E : thirdGapTerm 15=([0,1,2,3,5,6,7,133,134,135,261,262,263,264],7) := by decide
  have lo (x : ℕ) (hx : x<71) : thirdGapMap n x=x := by
    simp [thirdGapMap,sh,hx,show x<135 by omega,show x<263 by omega]
  have mid (x : ℕ) (h₁ : 71≤x) (h₂ : x<135) : thirdGapMap n x=x+n := by
    simp [thirdGapMap,sh,if_neg (show ¬x<71 by omega),h₂,show x<263 by omega]
  have high (x : ℕ) (h₁ : 135≤x) (h₂ : x<263) : thirdGapMap n x=x+2*n := by
    simp only [thirdGapMap,Function.comp_apply,sh,h₂,if_true,
      if_neg (show ¬x<135 by omega),if_neg (show ¬x+n<71 by omega)]
    omega
  have top (x : ℕ) (h : 263≤x) : thirdGapMap n x=x+3*n := by
    simp only [thirdGapMap,Function.comp_apply,sh,if_neg (show ¬x<263 by omega),
      if_neg (show ¬x+n<135 by omega),if_neg (show ¬x+n+n<71 by omega)]
    omega
  simp only [thirdGapState,E,thirdTerminal,mapRow,List.map_cons,List.map_nil,
    lo 0 (by decide),lo 1 (by decide),lo 2 (by decide),lo 3 (by decide),lo 5 (by decide),
    lo 6 (by decide),lo 7 (by decide),mid 133 (by decide) (by decide),mid 134 (by decide) (by decide),
    high 135 (by decide) (by decide),high 261 (by decide) (by decide),high 262 (by decide) (by decide),
    top 263 (by decide),top 264 (by decide)]

def initThirdCompleted (n : ℕ) : Pat :=
  let P := thirdGapBody n
  comp (P++[thirdCopyRow n]) (P.length+1) (List.range' (136+2*n) 125).reverse

theorem init_third_completion (n : ℕ) :
    Raw.case (thirdGapState n 15)=.M ∧ M (thirdGapState n 15)=some (initThirdCompleted n) := by
  rw [init_third_exact_terminal]
  let P := thirdGapBody n
  let t := thirdTerminal n
  let r := thirdCopyRow n
  have L : P.length=262+3*n := third_gap_body_length n
  have select : P.getD 5 ([],0)=([0,1,2,3,5,6,7],3) := by
    unfold P thirdGapBody twoGapFrame frame
    rw [List.getD_append _ _ _ _ (by simp [twoGapLow_length]; omega),
      List.getD_append _ _ _ _ (by rw [twoGapLow_length]; decide)]
    decide
  have app : ap ([0,1,2,3,5,6,7] : Row) t 7=some r.1 := by
    simp (disch := omega) [t,r,thirdTerminal,thirdCopyRow,ap,apEntry,fromEnd,optMap,List.idxOf,
      List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some] <;> omega
  have cp := copied_one (P:=P) (t:=t) (s:=r.1) (l:=7) (a:=6)
    (by simp [t,thirdTerminal]) (by omega) (by decide) (by omega)
    (by simp [t,thirdTerminal,fromEnd]) (by simp [t,thirdTerminal,fromEnd]) (by rw [select]; exact app)
  rw [select] at cp
  change copied (P++[(t,7)])=some (P++[r]) at cp
  change Raw.case (P++[(t,7)])=.M ∧ M (P++[(t,7)])=some (initThirdCompleted n)
  refine ⟨?_,?_⟩
  · rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),kind_concat (by omega)]
    simp [t,thirdTerminal]
  · rw [complete_only_last cp (stable_of_local (third_body_local n)) (by simp [r,thirdCopyRow,suitable])]
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
    change some (comp (P++[r]) (P.length+1)
      (((chainXs (P++[r]) (135+2*n) (261+2*n) (261+2*n)).drop 1).dropLast))=_
    have chain := consecutive_chain (P++[r]) (135+2*n) (fun i hi=>by
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using third_prev n i hi r)
      126 (261+2*n) (by decide) (by omega)
    have eq : 135+2*n+126=261+2*n := by omega
    rw [eq] at chain
    rw [chain]
    have entries : (((List.range' (135+2*n) 127).reverse).drop 1).dropLast =
        (List.range' (136+2*n) 125).reverse := by
      rw [show (List.range' (135+2*n) 127) =
          (135+2*n)::(List.range' (136+2*n) 125++[261+2*n]) by
        conv_lhs => rw [List.range'_succ,List.range'_concat]
        simp only [Nat.one_mul,show 135+2*n+1=136+2*n by omega,
          show 136+2*n+125=261+2*n by omega]]
      simp
    rw [entries]
    rfl

theorem init_third_completed_size (n : ℕ) : (initThirdCompleted n).length=388+3*n := by
  unfold initThirdCompleted comp
  dsimp only
  rw [List.length_insertionSort,List.length_reverse,List.length_range',if_neg (by decide : ¬(125:ℕ)=0),
    Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  simp only [List.length_append,List.length_take,List.length_map,List.length_range,List.length_drop,
    List.length_singleton,third_gap_body_length]
  omega

theorem init_positive_child_moves_ninetyseven (m : ℕ) :
    moves 97 (firstInitPrefix++initChildRows (m+1))=some (initThirdCompleted (2^(m+1)-2)) := by
  have W := init_third_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_ninetysix m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_ninetyseven
