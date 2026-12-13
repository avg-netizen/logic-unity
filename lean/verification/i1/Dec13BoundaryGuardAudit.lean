import LogicUnity.Lanes.AstraA8.HistoryProfileInputGuard
import LogicUnity.Lanes.AstraA8.HistoryArchivedSavedWorlds
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check literal_guard_eq_inputs
#check named_moving_failure_split
#check input_guard_fixture
#check Worlds.Real.paid_limit
#check Worlds.Real.external_failure_moves
#check Worlds.Real.archived_M
#check Worlds.rank_archived_M

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryProfileArchiveGuard",
    "LogicUnity.Lanes.AstraA8.HistoryProfileInputGuard",
    "LogicUnity.Lanes.AstraA8.HistoryCompleteSavedReturns",
    "LogicUnity.Lanes.AstraA8.HistoryArchivedSavedWorlds"]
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
    logInfo m!"I1_BOUNDARY_GUARD_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete boundary guard audit"
  logInfo m!"I1_BOUNDARY_GUARD_CHECKED {modules.size} {declarations.length} {theorems}"
