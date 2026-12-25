import LogicUnity.CrossRepo.RoadWalls3CoverExact
open Lean in
run_cmd do
  let e ← getEnv
  let some i := e.getModuleIdx? `LogicUnity.CrossRepo.RoadWalls3CoverExact | return
  for (n,c) in e.constants.map₁.toList do
    if e.getModuleIdxFor? n == some i && !n.isInternal && c matches .thmInfo _ then
      logInfo m!"{n} : {← Elab.Command.liftCoreM (collectAxioms n)}"
