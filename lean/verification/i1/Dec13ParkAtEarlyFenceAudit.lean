import LogicUnity.Lanes.AstraA8.HistoryParkAtEarlyFenceExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.leftParkBand_strict
#check Worlds.Real.early_interior_and_tail_archives
#check Worlds.Real.park_after_early_fence
#check PacketExample.early_parking_pays_non_tight_fresh_target

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTail",
    "LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTailExample",
    "LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFenceExample",
    "LogicUnity.Lanes.AstraA8.HistoryParkAtEarlyFence",
    "LogicUnity.Lanes.AstraA8.HistoryParkAtEarlyFenceExample"]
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
    logInfo m!"I1_PARK_AT_EARLY_FENCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete park at early fence audit"
  logInfo m!"I1_PARK_AT_EARLY_FENCE_CHECKED {modules.size} {declarations.length} {theorems}"
