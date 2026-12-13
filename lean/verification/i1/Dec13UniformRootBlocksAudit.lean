import LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocksExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check shadow_rebase
#check shadow_crop_prefix
#check root_padded_block
#check PacketExample.block_relocates_to_changed_saved_context

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryRebaseRootPadding",
    "LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocks",
    "LogicUnity.Lanes.AstraA8.HistoryUniformRootBlocksExample"]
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
    logInfo m!"I1_UNIFORM_ROOT_BLOCKS_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete uniform root blocks audit"
  logInfo m!"I1_UNIFORM_ROOT_BLOCKS_CHECKED {modules.size} {declarations.length} {theorems}"
