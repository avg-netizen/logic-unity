import LogicUnity.Lanes.AstraA8.HistoryOneLowerLocalStageFailure
import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample
import LogicUnity.Lanes.AstraA8.HistoryUnboundedSimpleClearReceiverExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.step_three_mapped_old_reference_paid
#check Worlds.generated_stage_failure_local
#check Worlds.one_lower_old_stage_repeat_descends
#check PacketExample.one_lower_two_fresh_calls_ranked
#check PacketExample.fresh_rank_from_non_tight_native_receiver
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.step_three_mapped_old_reference_paid
#check Worlds.generated_stage_failure_local
#check Worlds.one_lower_old_stage_repeat_descends
#check PacketExample.one_lower_two_fresh_calls_ranked
#check PacketExample.fresh_rank_from_non_tight_native_receiver

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOneLowerLocalStageFailure",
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
    logInfo m!"I1_ONE_LOWER_LOCAL_STAGE_FAILURE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete one lower local stage failure audit"
  logInfo m!"I1_ONE_LOWER_LOCAL_STAGE_FAILURE_CHECKED {modules.size} {declarations.length} {theorems}"
