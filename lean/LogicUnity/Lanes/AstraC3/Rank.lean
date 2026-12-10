import LogicUnity.Lanes.AstraC3.RankF
import LogicUnity.Lanes.AstraC3.RankT
import LogicUnity.Lanes.AstraC3.RankA
import LogicUnity.Lanes.AstraC3.RankB
import LogicUnity.Lanes.AstraC3.RankC
import LogicUnity.Lanes.AstraC3.Reduction

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix

theorem strict_rank_ge_three (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) {r} (hs : I.StrictlyOrients r) {s} (hd : IsDigit s) :
    3 ≤ (leading I s).rank := by
  cases s <;> first | exact False.elim hd | exact rank_three_d0 I hw h00 hs |
    exact rank_three_d1 I hw h00 hs | exact rank_three_d2 I hw h00 hs |
    exact rank_three_f I hw h00 hs | exact rank_three_t I hw h00 hs

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_rank_ge_three
