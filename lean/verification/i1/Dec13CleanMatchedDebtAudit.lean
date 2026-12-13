import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check minimize_stable_block
#check minimize_clean_block
#check Real.clean_matched_debt_older_target
#check Real.clean_six_matched_debt_unique_older
#check CleanMatchedDebtExample.literal_old_fresh

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryStableClassReturns",
    "LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt",
    "LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebt",
    "LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample"]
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
    logInfo m!"I1_CLEAN_MATCHED_DEBT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete clean matched debt audit"
  logInfo m!"I1_CLEAN_MATCHED_DEBT_CHECKED {modules.size} {declarations.length} {theorems}"
