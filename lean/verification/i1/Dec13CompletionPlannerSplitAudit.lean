import LogicUnity.Lanes.AstraA8.HistoryCompletionPlannerSplitExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.clear_iter_old_projection
#check Worlds.completion_generated_seeds_old_projection
#check Worlds.completion_old_plan_independent
#check PacketExample.actual_split_completion_plans

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryCompletionPlannerSplit",
    "LogicUnity.Lanes.AstraA8.HistoryCompletionPlannerSplitExample"]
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
    logInfo m!"I1_COMPLETION_PLANNER_SPLIT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete completion planner split audit"
  logInfo m!"I1_COMPLETION_PLANNER_SPLIT_CHECKED {modules.size} {declarations.length} {theorems}"
