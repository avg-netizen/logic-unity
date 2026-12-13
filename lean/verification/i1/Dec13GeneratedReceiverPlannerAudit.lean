import LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlannerExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.generated_clear_schedule_or_rank_debt
#check PacketExample.generated_two_stage_schedule_is_paid

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlanner",
    "LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlannerExample"]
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
    logInfo m!"I1_GENERATED_RECEIVER_PLANNER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete generated receiver planner audit"
  logInfo m!"I1_GENERATED_RECEIVER_PLANNER_CHECKED {modules.size} {declarations.length} {theorems}"
