import LogicUnity.Lanes.AstraA6.InitSeventhCompletionEndpoint
import LogicUnity.Lanes.AstraA6.InitNinthRangeTrace

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_six_two_one (m : ℕ) :
    moves 621 (firstInitPrefix++initChildRows (m+1))=some (ninthRunState (2^(m+1)-2) 88) := by
  have earlier := init_positive_child_moves_five_three_three m
  rw [init_seventh_completed_frame,←ninth_run_start] at earlier
  exact moves_append_checked earlier (init_ninth_run_moves _ 0 88 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_six_two_one
