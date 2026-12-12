import LogicUnity.CrossRepo.RawLeastBadCap

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawLinearExpansion

private def sample : Pat :=
  base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3)]

example : E sample 3 = some ((linearRun 7 (sample.dropLast++[tag 3 4])).dropLast) := by decide

#check LogicUnity.CrossRepo.RawLeastBadCap.Transition
#check LogicUnity.CrossRepo.RawLinearExpansion.E_linear
#print axioms LogicUnity.CrossRepo.RawLinearExpansion.limit_row_form
#print axioms LogicUnity.CrossRepo.RawLinearExpansion.E_linear
#print axioms LogicUnity.CrossRepo.RawLeastBadCap.Transport.rank
