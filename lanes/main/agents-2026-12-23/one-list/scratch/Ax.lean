import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
import LogicUnity.CrossRepo.RoadWeakBaseOnlStd
open Lean Elab Command
-- All declarations of the module: the axioms that occur, and the number of declarations.
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`LogicUnity.CrossRepo).isPrefixOf env.header.moduleNames[i.toNat]! && (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseOnl").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
