import LogicUnity.Lanes.AstraA8.HistoryFreshRelayRetainedReceiptExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.saved_of_supported_strict_left
#check Worlds.fresh_strict_left_needs_rewind
#check Worlds.retained_same_head_fresh_spends
#check Worlds.retained_left_obstruction_descends
#check PacketExample.old_receipt_changes_fresh_status

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayRetainedReceipt",
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayRetainedReceiptExample"]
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
    logInfo m!"I1_FRESH_RELAY_RETAINED_RECEIPT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh relay retained receipt audit"
  logInfo m!"I1_FRESH_RELAY_RETAINED_RECEIPT_CHECKED {modules.size} {declarations.length} {theorems}"
