import LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalenceExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check hardFresh_iff_sparse
#check root_padded_worlds_for
#check six_real_iff_sparse
#check six_block_iff_sparse
#check PacketExample.genuine_compression_has_equivalent_total_test

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryRootPaddedPolicy",
    "LogicUnity.Lanes.AstraA8.HistoryPhysicalRootRealization",
    "LogicUnity.Lanes.AstraA8.HistorySparseGapDilation",
    "LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalence",
    "LogicUnity.Lanes.AstraA8.HistorySixSparseEquivalenceExample"]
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
    logInfo m!"I1_SIX_SPARSE_EQUIVALENCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_SIX_SPARSE_EQUIVALENCE_CHECKED {modules.size} {declarations.length} {theorems}"
