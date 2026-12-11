import LogicUnity.Lanes.AstraA6.InitSeventhCompletion

/-! The seventh completion fills the high band without changing the
six inherited gap addresses. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private theorem sorted_reverse_range (s l : ℕ) :
    ((List.range' s l).reverse).insertionSort (·≤·)=List.range' s l := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_le_range') ((List.perm_insertionSort _ _).trans (List.reverse_perm _))

private def header (n : ℕ) : Row := [515+4*n,516+4*n,517+5*n]
private def bridge (n : ℕ) : Row := [639+5*n,640+5*n,641+6*n]
private def entries (n : ℕ) : List ℕ := List.range' (518+5*n) 121
private def fillRow (n l : ℕ) : Row :=
  header n++(entries n).take l++bridge n++List.range' (642+6*n) l

def seventhFill (n : ℕ) : Pat := (List.range 121).map (fun i=>(fillRow n (i+1),3+i+1))
def seventhFillTerminal (n : ℕ) : Row × ℕ := (fillRow n 121++[763+6*n],124)

theorem init_seventh_completed_rows (n : ℕ) :
    initSeventhCompleted n=seventhCompletionPrefix n++seventhFill n++[seventhFillTerminal n] := by
  unfold initSeventhCompleted comp
  dsimp only
  rw [sorted_reverse_range,List.length_range',if_neg (by decide : ¬(121:ℕ)=0),
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (seventhCompletionPrefix n++[seventhCompletedCopy n]).take (seventhCompletionPrefix n).length=seventhCompletionPrefix n by simp,
    show (seventhCompletionPrefix n++[seventhCompletedCopy n]).drop ((seventhCompletionPrefix n).length+1)=[] by simp]
  simp only [List.map_nil,List.append_nil,seventhCompletedCopy,seventh_completion_prefix_length,seventhFill,seventhFillTerminal,
    fillRow,header,bridge,entries,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.dropLast_cons_cons,List.dropLast_singleton]
  have st : 640+6*n+1+1=642+6*n := by omega
  rw [st,show List.range' (642+6*n) 122=List.range' (642+6*n) 121++[763+6*n] by
    rw [List.range'_concat,Nat.one_mul,show 642+6*n+121=763+6*n by omega]]
  have tk : (List.range' (518+5*n) 121).take 121=List.range' (518+5*n) 121 :=
    List.take_of_length_le (by simp)
  simp only [List.append_assoc,tk]

theorem seventh_fill_even (n : ℕ) (z : Row × ℕ) (hz : z∈seventhFill n) :
    suitable z.1=false := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have bound : i < 121 := List.mem_range.mp hi
  have L : (fillRow n (i+1)).length=6+2*(i+1) := by
    simp only [fillRow,header,bridge,entries,List.length_append,List.length_take,
      List.length_range',List.length_cons,List.length_nil,min_eq_left (by omega : i+1≤121)]
    omega
  simp [suitable,L]

private theorem map_six_fourth (n x : ℕ) (lo : 391≤x) (hi : x<517) :
    sixthGapMap n x=x+4*n := by
  simp only [sixthGapMap,fifthGapMap,Function.comp_apply,sh,
    if_pos (by omega : x<641),if_pos hi,map_four_full n x lo]

private theorem map_six_fifth (n x : ℕ) (lo : 517≤x) (hi : x<641) :
    sixthGapMap n x=x+5*n := by
  simp only [sixthGapMap,Function.comp_apply,sh,if_pos hi,map_five_full n x lo]

theorem map_six_full (n x : ℕ) (hi : 641≤x) :
    sixthGapMap n x=x+6*n := by
  simp only [sixthGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge hi),
    map_five_full n (x+n) (by omega)]
  omega

private theorem map_six_shift_fills (n l : ℕ) :
    (fillRow 0 l).map (sixthGapMap n)=fillRow n l := by
  have E : (entries 0).map (sixthGapMap n)=entries n := by
    simp only [entries,Nat.mul_zero,Nat.add_zero]
    rw [List.map_congr_left (g:=fun x=>5*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_six_fifth n x (by omega) (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=5*n) 518 121 1)
  have L : (List.range' 642 l).map (sixthGapMap n)=List.range' (642+6*n) l := by
    rw [List.map_congr_left (g:=fun x=>6*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_six_full n x (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=6*n) 642 l 1)
  simp only [fillRow,List.map_append,List.map_take,E,header,bridge,Nat.mul_zero,Nat.add_zero,
    List.map_cons,List.map_nil,L,map_six_fourth n 515 (by decide) (by decide),
    map_six_fourth n 516 (by decide) (by decide),map_six_fifth n 517 (by decide) (by decide),
    map_six_fifth n 639 (by decide) (by decide),map_six_fifth n 640 (by decide) (by decide),
    map_six_full n 641 (by decide)]

theorem shifted_seventh_fill (n : ℕ) : (seventhFill 0).map (mapRow (sixthGapMap n))=seventhFill n := by
  simp only [seventhFill,List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,mapRow,map_six_shift_fills]

theorem shifted_seventh_terminal (n : ℕ) :
    mapRow (sixthGapMap n) (seventhFillTerminal 0)=seventhFillTerminal n := by
  simp only [seventhFillTerminal,mapRow,List.map_append,List.map_singleton,map_six_shift_fills,
    Nat.mul_zero,Nat.add_zero,map_six_full n 763 (by decide)]

theorem sixthGapFrame_rows (n : ℕ) (X : Pat) :
    sixthGapFrame n X=sixthGapFrame n []++X.map (mapRow (sixthGapMap n)) := by
  unfold sixthGapFrame
  simp only [List.map_nil,List.append_nil]
  rw [fifthGapFrame_rows n (seventhRefTail++seventhRefBand n++X.map (mapRow (sh 641 n))),
    fifthGapFrame_rows n (seventhRefTail++seventhRefBand n)]
  simp only [List.map_append,←List.append_assoc,List.map_map]
  congr 2
  funext r
  cases r
  simp only [Function.comp_apply,mapRow,List.map_map,sixthGapMap]

theorem init_seventh_completed_frame (n : ℕ) :
    initSeventhCompleted n=sixthGapFrame n (seventhFill 0)++[mapRow (sixthGapMap n) (seventhFillTerminal 0)] := by
  rw [init_seventh_completed_rows,sixthGapFrame_rows,shifted_seventh_fill,shifted_seventh_terminal]
  simp only [seventhCompletionPrefix,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_seventh_completed_frame
