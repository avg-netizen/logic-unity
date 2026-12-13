import LogicUnity.Lanes.AstraA8.HistoryFreshRelayBoundaryChargeExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.prefix_before_return_is_mapped_prefix
#check Worlds.sparse_relay_receiving_in_new_band
#check Worlds.same_head_bounce_spends_or_strict_left
#check PacketExample.boundary_and_strict_left_have_different_charges

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayBoundaryCharge",
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayBoundaryChargeExample"]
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
    logInfo m!"I1_FRESH_RELAY_BOUNDARY_CHARGE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh relay boundary charge audit"
  logInfo m!"I1_FRESH_RELAY_BOUNDARY_CHARGE_CHECKED {modules.size} {declarations.length} {theorems}"
