import LogicUnity.CrossRepo.RawCompleteObstruction

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawEarlierCut

private def earlier : Pat := base++[nodeRow 0 3,nodeRow 3 4,nodeRow 4 5]
private def localCut : Pat := base++[nodeRow 0 3,nodeRow 3 4,nodeRow 3 5]

example : source earlier=4 := by decide
example : (E earlier 1).map source=some 3 := by decide
example : span earlier=1 := by decide
example : (E earlier 1).map span=some 2 := by decide

example : source localCut=3 := by decide
example : span localCut=2 := by decide
example : (E localCut 1).map source=some 5 := by decide
example : (E localCut 1).map span=some 1 := by decide

#print axioms consecutive_limits
#print axioms earlier_source_or_many_M
#print axioms LogicUnity.CrossRepo.RawCompleteObstruction.failure_iff_remaining
