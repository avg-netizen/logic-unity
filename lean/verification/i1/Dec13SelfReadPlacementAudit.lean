import LogicUnity.Lanes.AstraA8.HistorySelfReadPlacementExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check Real.clean_self_read_placement
#check Real.self_read_crossed_source_spare
#check not_direct_self_read_across_source
#check SelfReadPlacementExample.dormant_receipt_placement
#check SelfReadPlacementExample.lowest_source_no_placement

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistorySelfReadPlacement",
    "LogicUnity.Lanes.AstraA8.HistorySelfReadPlacementExample"]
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
    logInfo m!"I1_SELF_READ_PLACEMENT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete self-read placement audit"
  logInfo m!"I1_SELF_READ_PLACEMENT_CHECKED {modules.size} {declarations.length} {theorems}"
