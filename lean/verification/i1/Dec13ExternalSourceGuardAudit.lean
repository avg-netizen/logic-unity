import LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuardExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check Real.external_ordinary_clear_iff
#check Real.external_completed_clear_iff
#check Real.matched_external_payment
#check ExternalSourceGuardExample.actual_old_source_test

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuard", "LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuardExample", "LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebind"]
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
    logInfo m!"I1_EXTERNAL_SOURCES_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete external source guard audit"
  logInfo m!"I1_EXTERNAL_SOURCES_CHECKED {modules.size} {declarations.length} {theorems}"
