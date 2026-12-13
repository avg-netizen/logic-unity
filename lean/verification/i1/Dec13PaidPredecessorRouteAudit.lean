import LogicUnity.Lanes.AstraA8.HistoryPaidPredecessorRoutesExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check Real.path_paid_names
#check Real.internal_open_root_new
#check Real.internal_promotion_first_unpaid
#check Real.unpaid_hop_position
#check PaidRouteExample.first_unpaid_control
#check PaidRouteExample.paid_route_control

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryPaidPredecessorRoutes", "LogicUnity.Lanes.AstraA8.HistoryPaidPredecessorRoutesExample"]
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
    logInfo m!"I1_PAID_ROUTE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete paid predecessor route audit"
  logInfo m!"I1_PAID_ROUTE_CHECKED {modules.size} {declarations.length} {theorems}"
