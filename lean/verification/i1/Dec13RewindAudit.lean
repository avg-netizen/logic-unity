import LogicUnity.Lanes.AstraA8.HistoryRewindPlannerExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
#check Real.clearClosed
#check replay_exact
#check minimum_rewind
#check minimum_rewind_rank_outcomes
#check PaymentExample.nonempty_minimum_rewind

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryClearPlanner", "LogicUnity.Lanes.AstraA8.HistoryRewindPlanner", "LogicUnity.Lanes.AstraA8.HistoryRewindPlannerExample"]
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
    logInfo m!"I1_REWIND_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete rewind planner audit"
  logInfo m!"I1_REWIND_CHECKED {modules.size} {declarations.length} {theorems}"
