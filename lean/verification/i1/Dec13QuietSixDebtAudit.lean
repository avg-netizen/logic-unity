import LogicUnity.Lanes.AstraA8.HistoryQuietSixDebtExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check failed_clear_six_payment_marked
#check one_input_fresh_rank_single_receiver
#check PacketExample.dormant_lower_receipt_still_allows_single_save_rank
#check Obstruction.one_input_quiet_exact_debt

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistorySixOneInputSingleSave",
    "LogicUnity.Lanes.AstraA8.HistorySixSingleReceiverDebt",
    "LogicUnity.Lanes.AstraA8.HistoryQuietSixDebt",
    "LogicUnity.Lanes.AstraA8.HistoryQuietSixDebtExample"]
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
    logInfo m!"I1_QUIET_SIX_DEBT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_QUIET_SIX_DEBT_CHECKED {modules.size} {declarations.length} {theorems}"
