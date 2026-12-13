import LogicUnity.Lanes.AstraA8.HistoryOneLowerBudgetedStages
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check one_lower_mapped_old_alphabet
#check one_lower_generated_stage_arity_bound
#check local_clear_conflict_of_unpaid
#check one_lower_bad_six_exit_budgeted_stages

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerDebtBudget",
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerBudgetedStages"]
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
    logInfo m!"I1_ONE_LOWER_STAGE_BUDGET_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete one lower stage budget audit"
  logInfo m!"I1_ONE_LOWER_STAGE_BUDGET_CHECKED {modules.size} {declarations.length} {theorems}"
