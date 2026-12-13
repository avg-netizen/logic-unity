import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.one_lower_sparse_exit_shape
#check Worlds.one_lower_six_exit_has_generated_cuts
#check Worlds.one_lower_six_exit_rank_with_generated_guards
#check PacketExample.one_lower_two_fresh_calls_ranked
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.one_lower_sparse_exit_shape
#check Worlds.one_lower_six_exit_has_generated_cuts
#check Worlds.one_lower_six_exit_rank_with_generated_guards
#check PacketExample.one_lower_two_fresh_calls_ranked

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelay",
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample"]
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
    logInfo m!"I1_ONE_LOWER_FRESH_RELAY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete one lower fresh relay audit"
  logInfo m!"I1_ONE_LOWER_FRESH_RELAY_CHECKED {modules.size} {declarations.length} {theorems}"
