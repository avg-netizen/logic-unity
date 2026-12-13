import LogicUnity.Lanes.AstraA8.HistoryRewindSpliceExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
#check Real.open_source_does_not_cross_save
#check Real.open_name_crosses_at_most_one
#check clear_expanded_tail_iff
#check block_splice_at_saved
#check PaymentExample.reuse_later_rank_after_rewind

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryRewindSplice", "LogicUnity.Lanes.AstraA8.HistoryRewindSpliceExample"]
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
    logInfo m!"I1_REWIND_SPLICE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete rewind splice audit"
  logInfo m!"I1_REWIND_SPLICE_CHECKED {modules.size} {declarations.length} {theorems}"
