import LogicUnity.Lanes.AstraA8.HistoryPaymentExample
import LogicUnity.Lanes.AstraA8.HistoryPaidDescent
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History
#check PaymentExample.strictly_broader
#check six_iff_last
#check Obstruction.escalate
#check failure_unbounded_saves

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryDescent",
    "LogicUnity.Lanes.AstraA8.HistoryPayment", "LogicUnity.Lanes.AstraA8.HistoryPaymentExample",
    "LogicUnity.Lanes.AstraA8.HistoryPaidDescent"]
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
    logInfo m!"I1_PAYMENT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete Dec13 frontier audit"
  logInfo m!"I1_PAYMENT_CHECKED {modules.size} {declarations.length} {theorems}"

