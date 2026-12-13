import LogicUnity.Lanes.AstraA8.HistoryReadPrefixTransferExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check Real.external_prefix_clear_iff
#check Real.relative_prefix_paid
#check Real.first_relative_prefix_obstruction
#check ReadPrefixTransferExample.distinct_prefix_boundaries

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryExternalSourceGuard",
    "LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopy",
    "LogicUnity.Lanes.AstraA8.HistoryReadPrefixTransfer",
    "LogicUnity.Lanes.AstraA8.HistoryReadPrefixTransferExample"]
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
    logInfo m!"I1_READ_PREFIX_TRANSFER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete read-prefix transfer audit"
  logInfo m!"I1_READ_PREFIX_TRANSFER_CHECKED {modules.size} {declarations.length} {theorems}"
