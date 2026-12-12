import LogicUnity.Lanes.AstraA6.InitSeventhEndpoint
import LogicUnity.Lanes.AstraA6.InitEighthRangeTrace

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_five_three_two (m : ℕ) :
    moves 532 (firstInitPrefix++initChildRows (m+1))=some (eighthRunState (2^(m+1)-2) 39) := by
  have earlier := init_positive_child_moves_four_nine_three m
  rw [init_seventh_frame,←eighth_run_start] at earlier
  exact moves_append_checked earlier (init_eighth_run_moves _ 0 39 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_five_three_two
