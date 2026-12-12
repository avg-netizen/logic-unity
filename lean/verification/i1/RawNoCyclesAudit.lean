import LogicUnity.CrossRepo.RawNoCycles

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawBoundaryCore

private def completionExample : Pat :=
  base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,5,6],2),([0,1,4,6,7],2)]

example : (fullcomp completionExample 6)[5]? = some ([0,1,2,4,6,7],3) := by decide

example : core ((fullcomp completionExample 6).getD 5 ([],0)) = [0,1,4,6,7] := by decide

#check LogicUnity.CrossRepo.RawNoCycles.ranked_iff_no_growing_spine
#print axioms LogicUnity.CrossRepo.RawBoundaryCore.completed_core
#print axioms LogicUnity.CrossRepo.RawBoundaryCopy.copied_budget
#print axioms LogicUnity.CrossRepo.RawProtectedBoundary.boundary_budget
#print axioms LogicUnity.CrossRepo.RawNoCycles.every_infinite_path_grows
#print axioms LogicUnity.CrossRepo.RawNoCycles.no_valid_cycle
#print axioms LogicUnity.CrossRepo.RawNoCycles.ranked_iff_no_growing_spine
