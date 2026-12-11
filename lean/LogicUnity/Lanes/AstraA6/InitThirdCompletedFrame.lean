import LogicUnity.Lanes.AstraA6.InitThirdCompletion

/-! The 125 completed rows are an actual shifted reference chart
above the first three bands. Both predecessor addresses and new
own-successor addresses are accounted for. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

private theorem sorted_reverse_range (s l : ℕ) :
    ((List.range' s l).reverse).insertionSort (·≤·)=List.range' s l := by
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _)
    (List.pairwise_le_range') ((List.perm_insertionSort _ _).trans (List.reverse_perm _))

private def fillHeader (n : ℕ) : Row := [133+n,134+n,135+2*n]
private def fillBridge (n : ℕ) : Row := [261+2*n,262+2*n,263+3*n]
private def fillEntries (n : ℕ) : List ℕ := List.range' (136+2*n) 125
private def fillRow (n l : ℕ) : Row :=
  fillHeader n++(fillEntries n).take l++fillBridge n++List.range' (264+3*n) l

def thirdFill (n : ℕ) : Pat := (List.range 125).map (fun i=>(fillRow n (i+1),3+i+1))
def thirdFillTerminal (n : ℕ) : Row × ℕ := (fillRow n 125++[389+3*n],128)

theorem init_third_completed_rows (n : ℕ) :
    initThirdCompleted n=thirdGapBody n++thirdFill n++[thirdFillTerminal n] := by
  unfold initThirdCompleted comp
  dsimp only
  rw [sorted_reverse_range,List.length_range',if_neg (by decide : ¬(125:ℕ)=0),
      Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (thirdGapBody n++[thirdCopyRow n]).take (thirdGapBody n).length=thirdGapBody n by simp,
    show (thirdGapBody n++[thirdCopyRow n]).drop ((thirdGapBody n).length+1)=[] by simp]
  simp only [List.map_nil,List.append_nil,thirdCopyRow,third_gap_body_length,thirdFill,thirdFillTerminal,
    fillRow,fillHeader,fillBridge,fillEntries,List.take_succ_cons,List.take_zero,List.drop_succ_cons,
    List.drop_zero,List.dropLast_cons_cons,List.dropLast_singleton]
  have st : 262+3*n+1+1=264+3*n := by omega
  rw [st,show List.range' (264+3*n) 126=List.range' (264+3*n) 125++[389+3*n] by
    rw [List.range'_concat,Nat.one_mul,show 264+3*n+125=389+3*n by omega]]
  have tk : (List.range' (136+2*n) 125).take 125=List.range' (136+2*n) 125 :=
    List.take_of_length_le (by simp)
  simp only [List.append_assoc,tk]

theorem third_fill_even (n : ℕ) (z : Row × ℕ) (hz : z∈thirdFill n) :
    suitable z.1=false := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  have bound : i < 125 := List.mem_range.mp hi
  have L : (fillRow n (i+1)).length=6+2*(i+1) := by
    simp only [fillRow,fillHeader,fillBridge,fillEntries,List.length_append,List.length_take,
      List.length_range',List.length_cons,List.length_nil,min_eq_left (by omega : i+1≤125)]
    omega
  simp [suitable,L]

theorem third_fill_prev (n i : ℕ) (il : 2 ≤ i) (ih : i < 125) :
    fromEnd ((thirdFill n).getD i ([],0)).1 3=262+3*n+i := by
  have V : ((thirdFill n).getD i ([],0)).1=fillRow n (i+1) := by
    unfold thirdFill
    rw [List.getD_eq_getElem _ _ (by simpa using ih),List.getElem_map,List.getElem_range]
  rw [V]
  let U := fillHeader n++(fillEntries n).take (i+1)++fillBridge n
  change fromEnd (U++List.range' (264+3*n) (i+1)) 3=_
  unfold fromEnd
  have UU : U.length≤(U++List.range' (264+3*n) (i+1)).length-3 := by
    simp only [List.length_append,List.length_range']
    omega
  rw [List.getD_append_right _ _ _ _ UU]
  have idx : (U++List.range' (264+3*n) (i+1)).length-3-U.length=i-2 := by
    simp only [List.length_append,List.length_range']
    omega
  rw [idx,List.getD_eq_getElem _ _ (by simp),List.getElem_range']
  omega

private theorem map_three_choose_two (n x : ℕ) (lo : 135≤x) (hi : x<263) :
    thirdGapMap n x=x+2*n := by
  simp only [thirdGapMap,Function.comp_apply,sh,if_pos hi,
    if_neg (show ¬x<135 by omega),if_neg (show ¬x+n<71 by omega)]
  omega

theorem map_three_full (n x : ℕ) (hi : 263≤x) :
    thirdGapMap n x=x+3*n := by
  simp only [thirdGapMap,Function.comp_apply,sh,if_neg (show ¬x<263 by omega),
    if_neg (show ¬x+n<135 by omega),if_neg (show ¬x+n+n<71 by omega)]
  omega

private theorem map_three_middle (n x : ℕ) (lo : 71≤x) (hi : x<135) :
    thirdGapMap n x=x+n := by
  simp [thirdGapMap,sh,hi,show x<263 by omega,if_neg (show ¬x<71 by omega)]

private theorem map_shift_fills (n l : ℕ) :
    (fillRow 0 l).map (thirdGapMap n)=fillRow n l := by
  have E : (fillEntries 0).map (thirdGapMap n)=fillEntries n := by
    simp only [fillEntries,Nat.mul_zero,Nat.add_zero]
    rw [List.map_congr_left (g:=fun x=>2*n+x) (fun x hx=>by
      rw [List.mem_range'] at hx
      rw [map_three_choose_two n x (by obtain ⟨i,il,e⟩ := hx; simp only [Nat.one_mul] at e; omega)
        (by obtain ⟨i,il,e⟩ := hx; simp only [Nat.one_mul] at e; omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=2*n) 136 125 1)
  have L : (List.range' 264 l).map (thirdGapMap n)=List.range' (264+3*n) l := by
    rw [List.map_congr_left (g:=fun x=>3*n+x) (fun x hx=>by
      rw [List.mem_range'] at hx
      rw [map_three_full n x (by obtain ⟨i,il,e⟩ := hx; simp only [Nat.one_mul] at e; omega)]
      omega)]
    simpa only [Nat.add_comm] using (List.map_add_range' (a:=3*n) 264 l 1)
  simp only [fillRow,List.map_append,List.map_take,E,fillHeader,fillBridge,Nat.mul_zero,Nat.add_zero,
    List.map_cons,List.map_nil,L,map_three_middle n 133 (by decide) (by decide),
    map_three_middle n 134 (by decide) (by decide),
    map_three_choose_two n 135 (by decide) (by decide),map_three_choose_two n 261 (by decide) (by decide),
    map_three_choose_two n 262 (by decide) (by decide),map_three_full n 263 (by decide)]

private theorem shifted_third_fill (n : ℕ) : (thirdFill 0).map (mapRow (thirdGapMap n))=thirdFill n := by
  simp only [thirdFill,List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply,mapRow,map_shift_fills]

theorem shifted_third_terminal (n : ℕ) :
    mapRow (thirdGapMap n) (thirdFillTerminal 0)=thirdFillTerminal n := by
  simp only [thirdFillTerminal,mapRow,List.map_append,List.map_singleton,map_shift_fills,
    Nat.mul_zero,Nat.add_zero,map_three_full n 389 (by decide)]

theorem init_third_completed_frame (n : ℕ) :
    initThirdCompleted n=thirdGapFrame n (thirdFill 0)++[mapRow (thirdGapMap n) (thirdFillTerminal 0)] := by
  rw [init_third_completed_rows,thirdGapFrame_rows,shifted_third_fill,shifted_third_terminal,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_third_completed_frame
