import LogicUnity.Lanes.AstraA8.HistoryDemandedAccessExample
import LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check demanded_routes_iff_seams
#check demanded_test_accessible
#check demanded_test_path_counterpart
#check demanded_external_failure
#check DemandedExample.mirror_with_wrong_archive
#check DemandedExample.live_route_with_wrong_archive

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryDemandedRoutes", "LogicUnity.Lanes.AstraA8.HistoryProfileInternalLimit", "LogicUnity.Lanes.AstraA8.HistoryProfileInternalAnyM", "LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal", "LogicUnity.Lanes.AstraA8.HistoryDemandedAccess", "LogicUnity.Lanes.AstraA8.HistoryDemandedAccessExample"]
  let owned := fun n : Name => wanted.contains n.toString
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems+1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_DEMANDED_ACCESS_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete demanded access audit"
  logInfo m!"I1_DEMANDED_ACCESS_CHECKED {modules.size} {declarations.length} {theorems}"
