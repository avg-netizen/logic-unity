import LogicUnity.Lanes.AstraA8.HistoryPaddedFreshExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check padded_fresh_iff
#check role_saved_iff
#check role_horizon_iff
#check padded_fresh_frontier
#check PacketExample.padded_actual_fresh_target

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryPaddedFresh",
    "LogicUnity.Lanes.AstraA8.HistoryPaddedFreshExample"]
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
    logInfo m!"I1_PADDED_FRESH_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete padded fresh audit"
  logInfo m!"I1_PADDED_FRESH_CHECKED {modules.size} {declarations.length} {theorems}"
