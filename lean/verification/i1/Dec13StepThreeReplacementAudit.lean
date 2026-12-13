import LogicUnity.Lanes.AstraA8.HistoryStepThreeReplacementExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.step_three_old_read
#check Worlds.Real.step_three_self_read
#check Worlds.step_three_replacement_iff_suffix
#check Worlds.replacement_suffix_old_head_blocker
#check PacketExample.active_replacement_has_exact_source_blocker

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryBufferedSelfReadExample",
    "LogicUnity.Lanes.AstraA8.HistoryStepThreeReplacement",
    "LogicUnity.Lanes.AstraA8.HistoryStepThreeReplacementExample"]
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
    logInfo m!"I1_STEP_THREE_REPLACEMENT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete step three replacement audit"
  logInfo m!"I1_STEP_THREE_REPLACEMENT_CHECKED {modules.size} {declarations.length} {theorems}"
