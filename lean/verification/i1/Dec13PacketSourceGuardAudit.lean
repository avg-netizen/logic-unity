import LogicUnity.Lanes.AstraA8.HistoryPacketSourceGuardExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check packet_source_origin
#check sweep_clear_iff
#check sweep_old_source_iff
#check exact_promoted_source_receipt
#check PacketSourceGuardExample.exact_receipt_in_high_packet
#check PacketSourceGuardExample.low_head_does_not_require_all_old_names_saved

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryPacketSourceGuard", "LogicUnity.Lanes.AstraA8.HistoryPacketSourceGuardExample"]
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
    logInfo m!"I1_PACKET_GUARD_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete packet source guard audit"
  logInfo m!"I1_PACKET_GUARD_CHECKED {modules.size} {declarations.length} {theorems}"
