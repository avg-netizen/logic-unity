import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemand
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
#check paid_minimal
#check plan_iff_paid
#check PaymentExample.two_receivers_three_saves
#check Obstruction.top_demand
#check Demand.iterate_growth
#check failure_payment_alternatives

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryWorldPayments",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedDescent",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedDemand"]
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
    logInfo m!"I1_PAYMENT_TOWER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete payment tower audit"
  logInfo m!"I1_PAYMENT_TOWER_CHECKED {modules.size} {declarations.length} {theorems}"
