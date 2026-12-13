import LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStemExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.Block.join_same_context
#check Worlds.GuardedReceiverStem.block
#check Worlds.minimum_head_fresh_with_moving_receivers
#check PacketExample.fresh_rank_with_busy_retained_receiver

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStem",
    "LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStemExample"]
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
    logInfo m!"I1_FRESH_MOVING_RECEIVER_STEM_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh moving receiver stem audit"
  logInfo m!"I1_FRESH_MOVING_RECEIVER_STEM_CHECKED {modules.size} {declarations.length} {theorems}"
