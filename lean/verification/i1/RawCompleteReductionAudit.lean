import LogicUnity.CrossRepo.RawCompleteReduction

open LogicUnity.TrackA.Raw

private def witness : Pat :=
  base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,5,6],2),([0,1,4,6,7],2)]

private def beforeCut : Pat := witness++[nodeRow 0 7,nodeRow 7 8]
private def insideCut : Pat := witness++[nodeRow 0 7,nodeRow 6 8]

example : (fullcomp beforeCut 6).length=beforeCut.length+2 := by decide
example : case (fullcomp beforeCut 6)=.limit := by decide
example : E (fullcomp beforeCut 6) 2=(E beforeCut 2).map (fun Q=>fullcomp Q 6) := by decide
example : (E insideCut 2).map List.length=some 13 := by decide
example : (E (fullcomp insideCut 6) 2).map List.length=some 21 := by decide
example : E (fullcomp insideCut 6) 2=(E insideCut 2).map
    (fun Q=>[12,10,8,6].foldl fullcomp Q) := by decide

#print axioms LogicUnity.CrossRepo.RawNormalizationReduction.project_normalization
#print axioms LogicUnity.CrossRepo.RawExpansionCompletion.complete_before_cut
#print axioms LogicUnity.CrossRepo.RawReplicaCompletion.replica_step
#print axioms LogicUnity.CrossRepo.RawReplicaSweep.normalize_replicas
#print axioms LogicUnity.CrossRepo.RawCompleteReduction.normalization_limit
#print axioms LogicUnity.CrossRepo.RawCompleteReduction.general_i1_iff_complete
