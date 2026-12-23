import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove
import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtOrd

open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for m in [`LogicUnity.CrossRepo.RoadCrossRootMainTrackExt,`LogicUnity.CrossRepo.RoadCrossRootMainTrackExtClass,`LogicUnity.CrossRepo.RoadCrossRootMainTrackExtFive,`LogicUnity.CrossRepo.RoadCrossRootMainTrackExtOrd,`LogicUnity.CrossRepo.RoadCrossRootMainTrackTwo,`LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove] do
    let some i := env.getModuleIdx? m | logInfo m!"no module {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      let a ← Elab.Command.liftCoreM (collectAxioms c)
      if a.any (fun x => x != ``propext && x != ``Classical.choice && x != ``Quot.sound) then bad := bad.push c
  logInfo m!"{n} declarations in the new modules, with other axioms: {bad}"
open LogicUnity.CrossRepo.MainTrack LogicUnity.CrossRepo.MainTrack.Chain
#check @classify
#check @five_new
#check @extend_map
#check @ord_least_fails
#check @move_iff
#check @towered_action
#check @every_moves
#check @block_cofinal
#check @marks_not_two
#print axioms classify
#print axioms extend_map
#print axioms towered_action
#print axioms every_moves
