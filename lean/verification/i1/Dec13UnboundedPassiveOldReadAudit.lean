import LogicUnity.Lanes.AstraA8.HistoryUnboundedPassiveOldReadExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.simple_action_with_passive_names
#check Unbounded.Real.simple_read_no_missing
#check PacketExample.passive_moved_head_need_not_be_saved
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.simple_action_with_passive_names
#check Unbounded.Real.simple_read_no_missing
#check PacketExample.passive_moved_head_need_not_be_saved

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedPassiveOldRead",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedPassiveOldReadExample"]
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
    logInfo m!"I1_UNBOUNDED_PASSIVE_OLD_READ_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded passive old read audit"
  logInfo m!"I1_UNBOUNDED_PASSIVE_OLD_READ_CHECKED {modules.size} {declarations.length} {theorems}"
