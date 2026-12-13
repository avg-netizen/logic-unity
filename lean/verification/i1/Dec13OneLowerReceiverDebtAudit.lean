import LogicUnity.Lanes.AstraA8.HistoryOneLowerReceiverDebt
import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample
import LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiverExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.one_lower_bad_six_exit_has_receiver_debt
#check Worlds.paid_one_lower_rank_or_generated_debt
#check PacketExample.one_lower_two_fresh_calls_ranked
#check PacketExample.fresh_rank_from_non_tight_native_receiver
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.one_lower_bad_six_exit_has_receiver_debt
#check Worlds.paid_one_lower_rank_or_generated_debt
#check PacketExample.one_lower_two_fresh_calls_ranked
#check PacketExample.fresh_rank_from_non_tight_native_receiver

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerReceiverDebt",
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample"]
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
    logInfo m!"I1_ONE_LOWER_RECEIVER_DEBT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete one lower receiver debt audit"
  logInfo m!"I1_ONE_LOWER_RECEIVER_DEBT_CHECKED {modules.size} {declarations.length} {theorems}"
