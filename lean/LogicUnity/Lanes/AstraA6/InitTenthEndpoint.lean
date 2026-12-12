import LogicUnity.Lanes.AstraA6.InitEighthBandEndpoint
import LogicUnity.Lanes.AstraA6.InitTenthRangeTrace

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_six_six_nine (m : ℕ) :
    moves 669 (firstInitPrefix++initChildRows (m+1))=some (tenthRunState (2^(m+1)-2) 47) := by
  have earlier := init_positive_child_moves_six_two_two m
  rw [init_eighth_frame,←tenth_run_start] at earlier
  exact moves_append_checked earlier (init_tenth_run_moves _ 0 47 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_six_six_nine
