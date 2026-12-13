import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedgerExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.paid_after_completion_iff_contains_debt
#check Worlds.completionOldDebt_map
#check PacketExample.completion_reindexed_debt
#check PacketExample.same_debt_different_generated_faces

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedger",
    "LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedgerExample"]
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
    logInfo m!"I1_COMPLETION_RECEIPT_LEDGER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete completion receipt ledger audit"
  logInfo m!"I1_COMPLETION_RECEIPT_LEDGER_CHECKED {modules.size} {declarations.length} {theorems}"
