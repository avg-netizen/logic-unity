import LogicUnity.Lanes.AstraA8.HistoryWideReceiptQuotaExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.source_receipts_include_arity
#check Unbounded.ChargedWideExit.receipt_quota
#check Unbounded.Obstruction.full_paid_receipt_quota
#check Unbounded.receipt_quota_escapes_one_lower
#check PacketExample.literal_receipt_quota_is_sharp

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryWideReceiptQuota",
    "LogicUnity.Lanes.AstraA8.HistoryWideReceiptQuotaExample"]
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
    logInfo m!"I1_WIDE_RECEIPT_QUOTA_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete wide receipt quota audit"
  logInfo m!"I1_WIDE_RECEIPT_QUOTA_CHECKED {modules.size} {declarations.length} {theorems}"
