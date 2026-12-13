import LogicUnity.Lanes.AstraA8.HistoryLiveReceiptChargeExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.ChargedWideExit.live_grade_or_innovation
#check Unbounded.Obstruction.full_paid_live_innovation
#check Unbounded.live_chain_needs_recurring_innovation
#check PacketExample.identical_receipts_do_not_pin_live_role

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryLiveReceiptCharge",
    "LogicUnity.Lanes.AstraA8.HistoryLiveReceiptChargeExample"]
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
    logInfo m!"I1_LIVE_RECEIPT_CHARGE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete live receipt charge audit"
  logInfo m!"I1_LIVE_RECEIPT_CHARGE_CHECKED {modules.size} {declarations.length} {theorems}"
