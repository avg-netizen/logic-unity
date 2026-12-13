import LogicUnity.Lanes.AstraA8.HistorySparseClosure
import LogicUnity.Lanes.AstraA8.HistorySparseExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check persistent
#check Moves.map_ren
#check action
#check Obstruction.descend
#check fresh_iff
#check compressed_certificate

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistorySparseNames",
    "LogicUnity.Lanes.AstraA8.HistorySparseWorld",
    "LogicUnity.Lanes.AstraA8.HistorySparseRen",
    "LogicUnity.Lanes.AstraA8.HistorySparseAction",
    "LogicUnity.Lanes.AstraA8.HistorySparseSimple",
    "LogicUnity.Lanes.AstraA8.HistorySparseBudget",
    "LogicUnity.Lanes.AstraA8.HistorySparseDescent",
    "LogicUnity.Lanes.AstraA8.HistorySparseClosure",
    "LogicUnity.Lanes.AstraA8.HistorySparseExample"]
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
    logInfo m!"I1_SPARSE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete sparse-world audit"
  logInfo m!"I1_SPARSE_CHECKED {modules.size} {declarations.length} {theorems}"
