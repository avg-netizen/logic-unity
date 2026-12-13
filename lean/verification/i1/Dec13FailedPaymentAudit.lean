import LogicUnity.Lanes.AstraA8.HistoryFailedPayment
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
#check failed_clear_payment
#check canonical_plan_debt
#check first_two_dense_saves
#check clear_block_of_one_save

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryFailedPayment"]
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
    logInfo m!"I1_FAILED_PAYMENT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete failed payment audit"
  logInfo m!"I1_FAILED_PAYMENT_CHECKED {modules.size} {declarations.length} {theorems}"
