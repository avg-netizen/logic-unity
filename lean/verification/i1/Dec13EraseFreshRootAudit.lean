import LogicUnity.Lanes.AstraA8.HistoryEraseUnreferencedRootExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check erase_root_shadow
#check erase_root_fresh_failure
#check fresh_failures_iff_root_pruned
#check PacketExample.erase_marker_only_root
#check PacketExample.erase_rejects_live_target

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryEraseUnreferencedRoot",
    "LogicUnity.Lanes.AstraA8.HistoryEraseUnreferencedRootExample"]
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
    logInfo m!"I1_ERASE_FRESH_ROOT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete erase fresh root audit"
  logInfo m!"I1_ERASE_FRESH_ROOT_CHECKED {modules.size} {declarations.length} {theorems}"
