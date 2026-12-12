import LogicUnity.Lanes.AstraA6.InitEighthCompletion

/-! The eighth completion fills the high band without changing the
seven inherited gap addresses. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private theorem sorted_reverse_range (s l : ℕ) :
    ((List.range' s l).reverse).insertionSort (·≤·)=List.range' s l := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_le_range') ((List.perm_insertionSort _ _).trans (List.reverse_perm _))

private def header (n : ℕ) : Row := [639+5*n,640+5*n,641+6*n]
private def bridge (n : ℕ) : Row := [761+6*n,762+6*n,763+7*n]
private def entries (n : ℕ) : List ℕ := List.range' (642+6*n) 119
private def fillRow (n l : ℕ) : Row :=
  header n++(entries n).take l++bridge n++List.range' (764+7*n) l

def eighthFill (n : ℕ) : Pat := (List.range 119).map (fun i=>(fillRow n (i+1),3+i+1))
def eighthFillTerminal (n : ℕ) : Row × ℕ := (fillRow n 119++[883+7*n],122)

theorem init_eighth_completed_rows (n : ℕ) :
    initEighthCompleted n=eighthCompletionPrefix n++eighthFill n++[eighthFillTerminal n] := by
  unfold initEighthCompleted comp
  dsimp only
  rw [sorted_reverse_range,List.length_range',if_neg (by decide : ¬(119:ℕ)=0),
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (eighthCompletionPrefix n++[eighthCompletedCopy n]).take (eighthCompletionPrefix n).length=eighthCompletionPrefix n by simp,
    show (eighthCompletionPrefix n++[eighthCompletedCopy n]).drop ((eighthCompletionPrefix n).length+1)=[] by simp]
  simp only [List.map_nil,List.append_nil,eighthCompletedCopy,eighth_completion_prefix_length,eighthFill,eighthFillTerminal,
    fillRow,header,bridge,entries,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.dropLast_cons_cons,List.dropLast_singleton]
  have st : 762+7*n+1+1=764+7*n := by omega
  rw [st,show List.range' (764+7*n) 120=List.range' (764+7*n) 119++[883+7*n] by
    rw [List.range'_concat,Nat.one_mul,show 764+7*n+119=883+7*n by omega]]
  have tk : (List.range' (642+6*n) 119).take 119=List.range' (642+6*n) 119 :=
    List.take_of_length_le (by simp)
  simp only [List.append_assoc,tk]

theorem eighth_fill_even (n : ℕ) (z : Row × ℕ) (hz : z∈eighthFill n) :
    suitable z.1=false := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have bound : i < 119 := List.mem_range.mp hi
  have L : (fillRow n (i+1)).length=6+2*(i+1) := by
    simp only [fillRow,header,bridge,entries,List.length_append,List.length_take,
      List.length_range',List.length_cons,List.length_nil,min_eq_left (by omega : i+1≤119)]
    omega
  simp [suitable,L]

theorem map_seven_sixth (n x : ℕ) (lo : 641≤x) (hi : x<763) :
    seventhGapMap n x=x+6*n := by
  simp only [seventhGapMap,Function.comp_apply,sh,if_pos hi,map_six_full n x lo]

theorem map_seven_fifth (n x : ℕ) (lo : 517≤x) (hi : x<641) :
    seventhGapMap n x=x+5*n := by
  simp only [seventhGapMap,sixthGapMap,Function.comp_apply,sh,
    if_pos (by omega : x<763),if_pos hi,map_five_full n x lo]

theorem map_seven_full (n x : ℕ) (hi : 763≤x) :
    seventhGapMap n x=x+7*n := by
  simp only [seventhGapMap,Function.comp_apply,sh,if_neg (not_lt_of_ge hi),
    map_six_full n (x+n) (by omega)]
  omega

private theorem map_seven_shift_fills (n l : ℕ) :
    (fillRow 0 l).map (seventhGapMap n)=fillRow n l := by
  have E : (entries 0).map (seventhGapMap n)=entries n := by
    simp only [entries,Nat.mul_zero,Nat.add_zero]
    rw [List.map_congr_left (g:=fun x=>6*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_seven_sixth n x (by omega) (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=6*n) 642 119 1)
  have L : (List.range' 764 l).map (seventhGapMap n)=List.range' (764+7*n) l := by
    rw [List.map_congr_left (g:=fun x=>7*n+x) (fun x hx=>by
      obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
      simp only [Nat.one_mul] at e
      rw [map_seven_full n x (by omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=7*n) 764 l 1)
  simp only [fillRow,List.map_append,List.map_take,E,header,bridge,Nat.mul_zero,Nat.add_zero,
    List.map_cons,List.map_nil,L,map_seven_fifth n 639 (by decide) (by decide),
    map_seven_fifth n 640 (by decide) (by decide),map_seven_sixth n 641 (by decide) (by decide),
    map_seven_sixth n 761 (by decide) (by decide),map_seven_sixth n 762 (by decide) (by decide),
    map_seven_full n 763 (by decide)]

theorem shifted_eighth_fill (n : ℕ) : (eighthFill 0).map (mapRow (seventhGapMap n))=eighthFill n := by
  simp only [eighthFill,List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,mapRow,map_seven_shift_fills]

theorem shifted_eighth_terminal (n : ℕ) :
    mapRow (seventhGapMap n) (eighthFillTerminal 0)=eighthFillTerminal n := by
  simp only [eighthFillTerminal,mapRow,List.map_append,List.map_singleton,map_seven_shift_fills,
    Nat.mul_zero,Nat.add_zero,map_seven_full n 883 (by decide)]

theorem seventhGapFrame_rows (n : ℕ) (X : Pat) :
    seventhGapFrame n X=seventhGapFrame n []++X.map (mapRow (seventhGapMap n)) := by
  unfold seventhGapFrame
  simp only [List.map_nil,List.append_nil]
  rw [sixthGapFrame_rows n (eighthRefTail++eighthRefBand n++X.map (mapRow (sh 763 n))),
    sixthGapFrame_rows n (eighthRefTail++eighthRefBand n)]
  simp only [List.map_append,←List.append_assoc,List.map_map]
  congr 2
  funext r
  cases r
  simp only [Function.comp_apply,mapRow,List.map_map,seventhGapMap]

theorem init_eighth_completed_frame (n : ℕ) :
    initEighthCompleted n=seventhGapFrame n (eighthFill 0)++[mapRow (seventhGapMap n) (eighthFillTerminal 0)] := by
  rw [init_eighth_completed_rows,seventhGapFrame_rows,shifted_eighth_fill,shifted_eighth_terminal]
  simp only [eighthCompletionPrefix,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_eighth_completed_frame
