import LogicUnity.CrossRepo.RawNodeProjection

open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawNodeProjection

private def mixed : Pat :=
  base++[([0,1,2,3,4],2),nodeRow 3 4,nodeRow 0 5,([0,1,4,6,7],2),
    nodeRow 6 7]
private def deletion : Pat :=
  base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,([0,2,4,6,7],2)]
private def crossed : Pat := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 3 5,nodeRow 4 6]

example : (skeleton mixed)[5]?=some (nodeRow 0 6) := by decide
example : E (skeleton mixed) 2=(E mixed 2).map skeleton := by decide
example : case deletion=.del := by decide
example : case (skeleton deletion)=.successor := by decide
example : skeleton crossed=crossed := by decide

#print axioms skeleton_E
#print axioms projected_call
#print axioms pure_rows
#print axioms pure_stable
#print axioms beforeM_iff_pure
#print axioms pure_and_M
