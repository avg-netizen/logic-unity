import LogicUnity.Lanes.AstraA8.HistoryFreshExitRelayExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.width_six_earlier_or_relay
#check Worlds.step_two_relay_width_six_step_three
#check Unbounded.fresh_earlier_or_relay_transfer
#check PacketExample.actual_step_two_relays_to_step_three

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshExitRelay",
    "LogicUnity.Lanes.AstraA8.HistoryFreshExitRelayExample"]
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
    logInfo m!"I1_FRESH_EXIT_RELAY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh exit relay audit"
  logInfo m!"I1_FRESH_EXIT_RELAY_CHECKED {modules.size} {declarations.length} {theorems}"
