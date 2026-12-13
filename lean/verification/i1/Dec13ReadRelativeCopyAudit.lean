import LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopyExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check Real.clean_aligned_debt_older_target
#check read_relative_copy_align_iff
#check Real.read_relative_low_names
#check Real.clean_relative_debt_older_target
#check ReadRelativeCopyExample.paid_read_ignores_displaced_internal_save

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebt",
    "LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopy",
    "LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopyExample"]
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
    logInfo m!"I1_READ_RELATIVE_COPY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete read-relative copy audit"
  logInfo m!"I1_READ_RELATIVE_COPY_CHECKED {modules.size} {declarations.length} {theorems}"
