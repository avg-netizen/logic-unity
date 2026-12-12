import LogicUnity.Lanes.AstraA6.InitFifthCompletion

/-! Move 256 fills the preceding high chart without changing the
four existing width cutoffs. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private theorem sorted_reverse_range (s l : ℕ) :
    ((List.range' s l).reverse).insertionSort (·≤·)=List.range' s l := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_le_range') ((List.perm_insertionSort _ _).trans (List.reverse_perm _))

private def fillHeader (n : ℕ) : Row := [261+2*n,262+2*n,263+3*n]
private def fillBridge (n : ℕ) : Row := [389+3*n,390+3*n,391+4*n]
private def fillEntries (n : ℕ) : List ℕ := List.range' (264+3*n) 125
private def fillRow (n l : ℕ) : Row :=
  fillHeader n++(fillEntries n).take l++fillBridge n++List.range' (392+4*n) l

def fifthFill (n : ℕ) : Pat := (List.range 125).map (fun i=>(fillRow n (i+1),3+i+1))
def fifthFillTerminal (n : ℕ) : Row × ℕ := (fillRow n 125++[517+4*n],128)

theorem init_fifth_completed_rows (n : ℕ) :
    initFifthCompleted n=fifthCompletionPrefix n++fifthFill n++[fifthFillTerminal n] := by
  unfold initFifthCompleted comp
  dsimp only
  rw [sorted_reverse_range,List.length_range',if_neg (by decide : ¬(125:ℕ)=0),
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (fifthCompletionPrefix n++[fifthCompletedCopy n]).take (fifthCompletionPrefix n).length=fifthCompletionPrefix n by simp,
    show (fifthCompletionPrefix n++[fifthCompletedCopy n]).drop ((fifthCompletionPrefix n).length+1)=[] by simp]
  simp only [List.map_nil,List.append_nil,fifthCompletedCopy,fifth_completion_prefix_length,fifthFill,fifthFillTerminal,
    fillRow,fillHeader,fillBridge,fillEntries,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.dropLast_cons_cons,List.dropLast_singleton]
  have st : 390+4*n+1+1=392+4*n := by omega
  rw [st,show List.range' (392+4*n) 126=List.range' (392+4*n) 125++[517+4*n] by
    rw [List.range'_concat,Nat.one_mul,show 392+4*n+125=517+4*n by omega]]
  have tk : (List.range' (264+3*n) 125).take 125=List.range' (264+3*n) 125 :=
    List.take_of_length_le (by simp)
  simp only [List.append_assoc,tk]

theorem fifth_fill_even (n : ℕ) (z : Row × ℕ) (hz : z∈fifthFill n) :
    suitable z.1=false := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have bound : i < 125 := List.mem_range.mp hi
  have L : (fillRow n (i+1)).length=6+2*(i+1) := by
    simp only [fillRow,fillHeader,fillBridge,fillEntries,List.length_append,List.length_take,
      List.length_range',List.length_cons,List.length_nil,min_eq_left (by omega : i+1≤125)]
    omega
  simp [suitable,L]

private theorem map_four_second (n x : ℕ) (lo : 135≤x) (hi : x<263) :
    fourthGapMap n x=x+2*n := by
  simp only [fourthGapMap,thirdGapMap,Function.comp_apply,sh,if_pos (by omega : x<391),if_pos hi,
    if_neg (show ¬x<135 by omega),if_neg (show ¬x+n<71 by omega)]
  omega

private theorem map_four_third (n x : ℕ) (lo : 263≤x) (hi : x<391) :
    fourthGapMap n x=x+3*n := by
  simp only [fourthGapMap,Function.comp_apply,sh,if_pos hi,map_three_full n x lo]

theorem map_four_full (n x : ℕ) (hi : 391≤x) :
    fourthGapMap n x=x+4*n := by
  simp only [fourthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge hi),
    map_three_full n (x+n) (by omega)]
  omega

private theorem map_four_shift_fills (n l : ℕ) :
    (fillRow 0 l).map (fourthGapMap n)=fillRow n l := by
  have E : (fillEntries 0).map (fourthGapMap n)=fillEntries n := by
    simp only [fillEntries,Nat.mul_zero,Nat.add_zero]
    rw [List.map_congr_left (g:=fun x=>3*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_four_third n x (by omega) (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=3*n) 264 125 1)
  have L : (List.range' 392 l).map (fourthGapMap n)=List.range' (392+4*n) l := by
    rw [List.map_congr_left (g:=fun x=>4*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_four_full n x (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=4*n) 392 l 1)
  simp only [fillRow,List.map_append,List.map_take,E,fillHeader,fillBridge,Nat.mul_zero,Nat.add_zero,
    List.map_cons,List.map_nil,L,map_four_second n 261 (by decide) (by decide),
    map_four_second n 262 (by decide) (by decide),map_four_third n 263 (by decide) (by decide),
    map_four_third n 389 (by decide) (by decide),map_four_third n 390 (by decide) (by decide),
    map_four_full n 391 (by decide)]

theorem shifted_fifth_fill (n : ℕ) : (fifthFill 0).map (mapRow (fourthGapMap n))=fifthFill n := by
  simp only [fifthFill,List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,mapRow,map_four_shift_fills]

theorem shifted_fifth_terminal (n : ℕ) :
    mapRow (fourthGapMap n) (fifthFillTerminal 0)=fifthFillTerminal n := by
  simp only [fifthFillTerminal,mapRow,List.map_append,List.map_singleton,map_four_shift_fills,
    Nat.mul_zero,Nat.add_zero,map_four_full n 517 (by decide)]

theorem fourthGapFrame_rows (n : ℕ) (X : Pat) :
    fourthGapFrame n X=fourthGapFrame n []++X.map (mapRow (fourthGapMap n)) := by
  simp only [fourthGapFrame,thirdGapFrame_rows,List.map_append,List.map_nil,List.append_nil,←List.append_assoc,List.map_map]
  congr 2
  funext r
  cases r
  simp only [Function.comp_apply,mapRow,List.map_map,fourthGapMap]

theorem init_fifth_completed_frame (n : ℕ) :
    initFifthCompleted n=fourthGapFrame n (fifthFill 0)++[mapRow (fourthGapMap n) (fifthFillTerminal 0)] := by
  rw [init_fifth_completed_rows,fourthGapFrame_rows,shifted_fifth_fill,shifted_fifth_terminal]
  simp only [fifthCompletionPrefix,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_fifth_completed_frame
