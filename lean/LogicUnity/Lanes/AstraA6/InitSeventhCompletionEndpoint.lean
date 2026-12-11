import LogicUnity.Lanes.AstraA6.InitEighthEndpoint
import LogicUnity.Lanes.AstraA6.InitSeventhCompletedFrame

namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_five_three_three (m : ℕ) :
    moves 533 (firstInitPrefix++initChildRows (m+1))=some (initSeventhCompleted (2^(m+1)-2)) := by
  have W := init_seventh_completion (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_five_three_two m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_five_three_three
