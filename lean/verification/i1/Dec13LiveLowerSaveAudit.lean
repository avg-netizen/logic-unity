import LogicUnity.Lanes.AstraA8.HistoryLiveLowerSaveExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.one_live_lower_generated_stage_arity_bound
#check Worlds.one_live_lower_second_stage_exact_relay
#check PacketExample.one_live_lower_with_two_lower_receipts

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerDebtBudget",
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerExactDebtRelay",
    "LogicUnity.Lanes.AstraA8.HistoryLiveLowerSaveExample"]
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
    logInfo m!"I1_LIVE_LOWER_SAVE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete live lower save audit"
  logInfo m!"I1_LIVE_LOWER_SAVE_CHECKED {modules.size} {declarations.length} {theorems}"
