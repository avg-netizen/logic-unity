import LogicUnity.Lanes.AstraA6.InitSeventhRangeTrace
import LogicUnity.Lanes.AstraA6.InitSixGapTrace

/-! All positive p_init children take the next nonsingleton copy,
adding a sixth independent cut to the uniform finite chart. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem init_positive_child_moves_four_nine_three (m : ℕ) :
    moves 493 (firstInitPrefix++initChildRows (m+1))=
      some (initSeventhState (2^(m+1)-2)) := by
  have W := init_seventh_band_cross (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_four_nine_two m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_four_nine_three
