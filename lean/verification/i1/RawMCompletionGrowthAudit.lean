import LogicUnity.CrossRepo.RawCompletionCost

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawMCompletionGrowth RawCompletionCost

example : (sourceTape 1).length=4 := by decide
example : (copied (sourceTape 4)).map List.length=some 10 := by decide
example : (M (sourceTape 1)).map List.length=some 5 := by decide
example : (M (sourceTape 4)).map List.length=some 14 := by decide
example : (M (sourceTape 12)).map List.length=some 38 := by decide

#print axioms exact_boundary
#print axioms copied_not_complete
#print axioms sweep_cost
#print axioms M_cost
#print axioms M_exact_length
