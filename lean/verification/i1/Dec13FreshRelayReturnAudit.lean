import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturnExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.relay_return_right_archive
#check Worlds.marked_relay_return_right_archive
#check PacketExample.literal_relay_returns_via_right_archive

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturn",
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturnExample"]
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
    logInfo m!"I1_FRESH_RELAY_RETURN_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh relay return audit"
  logInfo m!"I1_FRESH_RELAY_RETURN_CHECKED {modules.size} {declarations.length} {theorems}"
