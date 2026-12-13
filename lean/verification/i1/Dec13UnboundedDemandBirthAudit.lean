import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemandBirthExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.Obstruction.full_payment_birth
#check Unbounded.Demand.fullIterate_birth_after_all_earlier
#check Unbounded.failure_full_payment_alternatives
#check PacketExample.full_payment_for_unbounded_relay_reservoir
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.Obstruction.full_payment_birth
#check Unbounded.Demand.fullIterate_birth_after_all_earlier
#check Unbounded.failure_full_payment_alternatives
#check PacketExample.full_payment_for_unbounded_relay_reservoir

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedDemandBirth",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedReceiptGenerations",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedDemandBirthExample"]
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
    logInfo m!"I1_UNBOUNDED_DEMAND_BIRTH_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded demand birth audit"
  logInfo m!"I1_UNBOUNDED_DEMAND_BIRTH_CHECKED {modules.size} {declarations.length} {theorems}"
