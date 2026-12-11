import LogicUnity.Lanes.AstraA6.InitTwelfthRangeTrace

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

theorem map_ninth_range (n k : ℕ) :
    (List.range' 879 k).map (seventhGapMap n)=List.range' (879+7*n) k := by
  rw [List.map_congr_left (g:=fun x=>7*n+x) (fun x hx=>by
    obtain ⟨i,il,e⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul] at e
    rw [map_seven_full n x (by omega)]
    omega)]
  simpa only [Nat.add_comm] using (List.map_add_range' (a:=7*n) 879 k 1)

theorem init_ninth_frame (n : ℕ) : initNinthState n=twelfthRunState n 0 := by
  rw [twelfthRunState,twelfth_run_start,seventhGapFrame_rows n (eighthFill 0++[initNinthFive 0])]
  simp only [initNinthState,initNinthBody,seventhGapFrame_rows n (eighthFill 0),
    List.map_append,List.map_singleton,initNinthFive,initNinthSix,mapRow,Nat.mul_zero,Nat.add_zero,
    map_ninth_range,List.append_assoc,List.singleton_append]

theorem init_positive_child_moves_eight_zero_nine (m : ℕ) :
    moves 809 (firstInitPrefix++initChildRows (m+1))=some (twelfthRunState (2^(m+1)-2) 70) := by
  have earlier := init_positive_child_moves_seven_three_nine m
  rw [init_ninth_frame] at earlier
  exact moves_append_checked earlier (init_twelfth_run_moves _ 0 70 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_eight_zero_nine
