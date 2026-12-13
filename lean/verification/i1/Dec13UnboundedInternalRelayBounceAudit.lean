import LogicUnity.Lanes.AstraA8.HistoryUnboundedInternalRelayBounceExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.sparse_internal_return_loses_original_arity
#check Worlds.marked_return_loses_original_arity_or_archive
#check PacketExample.literal_internal_bounce_increases_relay_arity_only

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedInternalRelayBounce",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedInternalRelayBounceExample"]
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
    logInfo m!"I1_UNBOUNDED_INTERNAL_RELAY_BOUNCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded internal relay bounce audit"
  logInfo m!"I1_UNBOUNDED_INTERNAL_RELAY_BOUNCE_CHECKED {modules.size} {declarations.length} {theorems}"
