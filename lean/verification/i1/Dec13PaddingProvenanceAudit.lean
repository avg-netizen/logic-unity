import LogicUnity.Lanes.AstraA8.HistoryPaddingProvenance
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check padding_graft_inherits
#check root_padding_M
#check root_padding_E_copies
#check PaddingOnly.aligned_pop

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryPaddingProvenance"]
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
    logInfo m!"I1_PADDING_PROVENANCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete padding provenance audit"
  logInfo m!"I1_PADDING_PROVENANCE_CHECKED {modules.size} {declarations.length} {theorems}"
