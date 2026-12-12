import LogicUnity.Lanes.AstraA6.InitEighthCompletedFrame
import LogicUnity.Lanes.AstraA6.InitEleventhRangeTrace

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_seven_three_eight (m : ℕ) :
    moves 738 (firstInitPrefix++initChildRows (m+1))=some (eleventhRunState (2^(m+1)-2) 68) := by
  have earlier := init_positive_child_moves_six_seven_zero m
  rw [init_eighth_completed_frame,←eleventh_run_start] at earlier
  exact moves_append_checked earlier (init_eleventh_run_moves _ 0 68 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_seven_three_eight
