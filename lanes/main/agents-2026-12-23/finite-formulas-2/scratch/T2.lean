import LogicUnity.CrossRepo.RoadWeakBaseFosList
import LogicUnity.CrossRepo.RoadWeakBaseFinSum
namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
noncomputable section
open Classical in
def dcO' : DfO (n := 2) (k := 0) fun _ _ v _ => cO (v 0) (v 1) := by
  unfold cO
  first
  | with_reducible apply DfO.ite; trace "red"
  | with_reducible_and_instances apply DfO.ite; trace "inst"
  | with_reducible refine DfO.ite ?_ ?_ ?_; trace "refine"
  | with_reducible_and_instances refine DfO.ite ?_ ?_ ?_; trace "refine inst"
  | apply DfO.ite; trace "default"
  all_goals dff
open Classical in
def dcO2 : DfO (n := 2) (k := 0) fun _ _ v _ => cO (v 0) (v 1) := by
  unfold cO
  with_reducible apply DfO.ite
  all_goals dff
end
end LogicUnity.CrossRepo.WeakBase.Uni
