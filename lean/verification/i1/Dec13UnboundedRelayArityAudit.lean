import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArityExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.non_earlier_relay_arity_interval
#check Worlds.sparse_external_exit_earlier_or_arity
#check PacketExample.literal_wide_relays_spend_arity

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArity",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArityExample"]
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
    logInfo m!"I1_UNBOUNDED_RELAY_ARITY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded relay arity audit"
  logInfo m!"I1_UNBOUNDED_RELAY_ARITY_CHECKED {modules.size} {declarations.length} {theorems}"
