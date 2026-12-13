import LogicUnity.Lanes.AstraA8.HistorySparseSeamExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check mapped_native_cut_in_world
#check routes_iff_seams
#check finish_of_internal_gaps
#check Worlds.persistent
#check Worlds.ranked_completed_M
#check literal_M_seam_cost
#check SeamExample.stable_literal
#check SeamExample.literal_completion_changes

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistorySparseCut",
    "LogicUnity.Lanes.AstraA8.HistorySparseSlice",
    "LogicUnity.Lanes.AstraA8.HistorySparseCompletion",
    "LogicUnity.Lanes.AstraA8.HistorySparseFinish",
    "LogicUnity.Lanes.AstraA8.HistorySparseFullWorld",
    "LogicUnity.Lanes.AstraA8.HistorySparseDebt",
    "LogicUnity.Lanes.AstraA8.HistorySparseSeamExample"]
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
    logInfo m!"I1_COMPLETION_SEAM_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete completion-seam audit"
  logInfo m!"I1_COMPLETION_SEAM_CHECKED {modules.size} {declarations.length} {theorems}"
