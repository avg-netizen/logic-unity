import LogicUnity.Lanes.AstraA8.HistoryProfileTransientBoundary
import LogicUnity.Lanes.AstraA8.HistoryProfileExternalFailure
import LogicUnity.Lanes.AstraA8.HistoryProfileFullInternalExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check archived_internal_limit
#check archived_internal_M_pos
#check full_internal_accessible
#check ArchivedExample.low_head_mirrors
#check ArchivedExample.internal_limit_all_indices
#check first_external_read
#check external_failure
#check archived_transient_boundary

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryProfileInternalLimit",
    "LogicUnity.Lanes.AstraA8.HistoryProfileInternalAnyM",
    "LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal",
    "LogicUnity.Lanes.AstraA8.HistoryProfileFullInternalExample",
    "LogicUnity.Lanes.AstraA8.HistoryProfileExternalExit",
    "LogicUnity.Lanes.AstraA8.HistoryProfileExternalFailure",
    "LogicUnity.Lanes.AstraA8.HistoryProfileTransientBoundary"]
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
    logInfo m!"I1_EXTERNAL_READ_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete external-read audit"
  logInfo m!"I1_EXTERNAL_READ_CHECKED {modules.size} {declarations.length} {theorems}"
