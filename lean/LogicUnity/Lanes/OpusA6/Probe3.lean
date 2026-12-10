import LogicUnity.Lanes.AstraA3.BO

namespace LogicUnity.Lanes.OpusA6.Probe3
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def tail2 (q : Pat) : Case × ℕ × Pat := (Raw.case q, q.length, q.drop (q.length-2))
def firstLimit (n : ℕ) : Pat := let a := n*(n+4); [(List.range' a 6, 3), ([0,1,2,a+4,a+5,a+6], 3)]

set_option maxRecDepth 100000 in
theorem tail_limit_6 : (moves 22 (paired 6)).map tail2 = some (.limit, 65, firstLimit 6) := by decide
set_option maxRecDepth 100000 in
theorem tail_limit_8 : (moves 28 (paired 8)).map tail2 = some (.limit, 101, firstLimit 8) := by decide

end LogicUnity.Lanes.OpusA6.Probe3

#print axioms LogicUnity.Lanes.OpusA6.Probe3.tail_limit_6
#print axioms LogicUnity.Lanes.OpusA6.Probe3.tail_limit_8
