import LogicUnity.Lanes.AstraA3.BO

namespace LogicUnity.Lanes.OpusA6.Probe2
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def tail2 (q : Pat) : Case × ℕ × Pat := (Raw.case q, q.length, q.drop (q.length-2))
def firstLimit (n : ℕ) : Pat := let a := n*(n+4); [(List.range' a 6, 3), ([0,1,2,a+4,a+5,a+6], 3)]

set_option maxRecDepth 100000 in
theorem tail_limit_3 : (moves 13 (paired 3)).map tail2 = some (.limit, 26, firstLimit 3) := by decide
set_option maxRecDepth 100000 in
theorem tail_limit_4 : (moves 16 (paired 4)).map tail2 = some (.limit, 37, firstLimit 4) := by decide

end LogicUnity.Lanes.OpusA6.Probe2

#print axioms LogicUnity.Lanes.OpusA6.Probe2.tail_limit_3
#print axioms LogicUnity.Lanes.OpusA6.Probe2.tail_limit_4
