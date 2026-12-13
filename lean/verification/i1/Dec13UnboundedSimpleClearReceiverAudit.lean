import LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiverExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.native_simple_clear_block
#check Worlds.Real.native_simple_clear_suffix
#check Worlds.minimum_head_fresh_with_receiver_stages
#check PacketExample.fresh_rank_from_non_tight_native_receiver
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.native_simple_clear_block
#check Worlds.Real.native_simple_clear_suffix
#check Worlds.minimum_head_fresh_with_receiver_stages
#check PacketExample.fresh_rank_from_non_tight_native_receiver

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiver",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiverExample"]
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
    logInfo m!"I1_UNBOUNDED_SIMPLE_CLEAR_RECEIVER_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded simple clear receiver audit"
  logInfo m!"I1_UNBOUNDED_SIMPLE_CLEAR_RECEIVER_CHECKED {modules.size} {declarations.length} {theorems}"
