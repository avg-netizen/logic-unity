import LogicUnity.CrossRepo.RoadRootWeakBase
import LogicUnity.CrossRepo.RoadRootMixed
import LogicUnity.CrossRepo.RoadRootTrackA
import LogicUnity.CrossRepo.RoadRootOneMeasure
import LogicUnity.CrossRepo.RoadRootCrossRoot
open Lean Elab Command
run_cmd do
  let env ← getEnv
  logInfo m!"{(env.header.moduleNames.filter fun m => m.getRoot == `LogicUnity).size} modules of the project"
