import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check LogicUnity.Lanes.AstraA8.Wide.finish_prefix_of_stable_head
#check Real.pay_completed_read_prefix
#check Real.relative_completed_prefix_paid
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample.actual_nonempty_packet_before_mismatch

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefix",
    "LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample"]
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
    logInfo m!"I1_COMPLETED_READ_PREFIX_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete completed read prefix audit"
  logInfo m!"I1_COMPLETED_READ_PREFIX_CHECKED {modules.size} {declarations.length} {theorems}"
