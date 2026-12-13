import LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPaddingExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.root_padding_preserves_dormant_archive_guard
#check Unbounded.dormantBelow_rename
#check PacketExample.padded_archive_guard_with_virtual_cut

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPadding",
    "LogicUnity.Lanes.AstraA8.HistoryArchiveGuardRootPaddingExample"]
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
    logInfo m!"I1_ARCHIVE_ROOT_PADDING_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_ARCHIVE_ROOT_PADDING_CHECKED {modules.size} {declarations.length} {theorems}"
