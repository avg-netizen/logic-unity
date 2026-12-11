import LogicUnity.Lanes.AstraA6.InitSixthCompletion

/-! The sixth completion fills the high band without changing the
five inherited gap addresses. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private theorem sorted_reverse_range (s l : ℕ) :
    ((List.range' s l).reverse).insertionSort (·≤·)=List.range' s l := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_le_range') ((List.perm_insertionSort _ _).trans (List.reverse_perm _))

private def header (n : ℕ) : Row := [389+3*n,390+3*n,391+4*n]
private def bridge (n : ℕ) : Row := [515+4*n,516+4*n,517+5*n]
private def entries (n : ℕ) : List ℕ := List.range' (392+4*n) 123
private def fillRow (n l : ℕ) : Row :=
  header n++(entries n).take l++bridge n++List.range' (518+5*n) l

def sixthFill (n : ℕ) : Pat := (List.range 123).map (fun i=>(fillRow n (i+1),3+i+1))
def sixthFillTerminal (n : ℕ) : Row × ℕ := (fillRow n 123++[641+5*n],126)

theorem init_sixth_completed_rows (n : ℕ) :
    initSixthCompleted n=sixthCompletionPrefix n++sixthFill n++[sixthFillTerminal n] := by
  unfold initSixthCompleted comp
  dsimp only
  rw [sorted_reverse_range,List.length_range',if_neg (by decide : ¬(123:ℕ)=0),
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (sixthCompletionPrefix n++[sixthCompletedCopy n]).take (sixthCompletionPrefix n).length=sixthCompletionPrefix n by simp,
    show (sixthCompletionPrefix n++[sixthCompletedCopy n]).drop ((sixthCompletionPrefix n).length+1)=[] by simp]
  simp only [List.map_nil,List.append_nil,sixthCompletedCopy,sixth_completion_prefix_length,sixthFill,sixthFillTerminal,
    fillRow,header,bridge,entries,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.dropLast_cons_cons,List.dropLast_singleton]
  have st : 516+5*n+1+1=518+5*n := by omega
  rw [st,show List.range' (518+5*n) 124=List.range' (518+5*n) 123++[641+5*n] by
    rw [List.range'_concat,Nat.one_mul,show 518+5*n+123=641+5*n by omega]]
  have tk : (List.range' (392+4*n) 123).take 123=List.range' (392+4*n) 123 :=
    List.take_of_length_le (by simp)
  simp only [List.append_assoc,tk]

theorem sixth_fill_even (n : ℕ) (z : Row × ℕ) (hz : z∈sixthFill n) :
    suitable z.1=false := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have bound : i < 123 := List.mem_range.mp hi
  have L : (fillRow n (i+1)).length=6+2*(i+1) := by
    simp only [fillRow,header,bridge,entries,List.length_append,List.length_take,
      List.length_range',List.length_cons,List.length_nil,min_eq_left (by omega : i+1≤123)]
    omega
  simp [suitable,L]

private theorem map_five_third (n x : ℕ) (lo : 263≤x) (hi : x<391) :
    fifthGapMap n x=x+3*n := by
  simp only [fifthGapMap,fourthGapMap,Function.comp_apply,sh,if_pos (by omega : x<517),if_pos hi,
    map_three_full n x lo]

private theorem map_five_fourth (n x : ℕ) (lo : 391≤x) (hi : x<517) :
    fifthGapMap n x=x+4*n := by
  simp only [fifthGapMap,Function.comp_apply,sh,if_pos hi,map_four_full n x lo]

theorem map_five_full (n x : ℕ) (hi : 517≤x) :
    fifthGapMap n x=x+5*n := by
  simp only [fifthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge hi),
    map_four_full n (x+n) (by omega)]
  omega

private theorem map_five_shift_fills (n l : ℕ) :
    (fillRow 0 l).map (fifthGapMap n)=fillRow n l := by
  have E : (entries 0).map (fifthGapMap n)=entries n := by
    simp only [entries,Nat.mul_zero,Nat.add_zero]
    rw [List.map_congr_left (g:=fun x=>4*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_five_fourth n x (by omega) (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=4*n) 392 123 1)
  have L : (List.range' 518 l).map (fifthGapMap n)=List.range' (518+5*n) l := by
    rw [List.map_congr_left (g:=fun x=>5*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_five_full n x (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=5*n) 518 l 1)
  simp only [fillRow,List.map_append,List.map_take,E,header,bridge,Nat.mul_zero,Nat.add_zero,
    List.map_cons,List.map_nil,L,map_five_third n 389 (by decide) (by decide),
    map_five_third n 390 (by decide) (by decide),map_five_fourth n 391 (by decide) (by decide),
    map_five_fourth n 515 (by decide) (by decide),map_five_fourth n 516 (by decide) (by decide),
    map_five_full n 517 (by decide)]

theorem shifted_sixth_fill (n : ℕ) : (sixthFill 0).map (mapRow (fifthGapMap n))=sixthFill n := by
  simp only [sixthFill,List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,mapRow,map_five_shift_fills]

theorem shifted_sixth_terminal (n : ℕ) :
    mapRow (fifthGapMap n) (sixthFillTerminal 0)=sixthFillTerminal n := by
  simp only [sixthFillTerminal,mapRow,List.map_append,List.map_singleton,map_five_shift_fills,
    Nat.mul_zero,Nat.add_zero,map_five_full n 641 (by decide)]

theorem fifthGapFrame_rows (n : ℕ) (X : Pat) :
    fifthGapFrame n X=fifthGapFrame n []++X.map (mapRow (fifthGapMap n)) := by
  unfold fifthGapFrame
  simp only [List.map_nil,List.append_nil]
  rw [fourthGapFrame_rows n (sixthRefTail++sixthRefBand n++X.map (mapRow (sh 517 n))),
    fourthGapFrame_rows n (sixthRefTail++sixthRefBand n)]
  simp only [List.map_append,←List.append_assoc,List.map_map]
  congr 2
  funext r
  cases r
  simp only [Function.comp_apply,mapRow,List.map_map,fifthGapMap]

theorem init_sixth_completed_frame (n : ℕ) :
    initSixthCompleted n=fifthGapFrame n (sixthFill 0)++[mapRow (fifthGapMap n) (sixthFillTerminal 0)] := by
  rw [init_sixth_completed_rows,fifthGapFrame_rows,shifted_sixth_fill,shifted_sixth_terminal]
  simp only [sixthCompletionPrefix,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_sixth_completed_frame
