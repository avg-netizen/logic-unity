import LogicUnity.Lanes.AstraA3.BO

namespace LogicUnity.Lanes.OpusA6.Probe
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2

def tail2 (q : Pat) : Case × ℕ × Pat := (Raw.case q, q.length, q.drop (q.length-2))

theorem tail_limit_1 : (moves 7 (paired 1)).map tail2 =
    some (.limit, 10, [([5,6,7,8,9,10],3),([0,1,2,9,10,11],3)]) := by decide

end LogicUnity.Lanes.OpusA6.Probe

#print axioms LogicUnity.Lanes.OpusA6.Probe.tail_limit_1
