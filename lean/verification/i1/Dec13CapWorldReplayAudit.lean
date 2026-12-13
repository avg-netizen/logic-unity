import LogicUnity.Lanes.AstraA7.OrbitCapReplay
import LogicUnity.CrossRepo.RawFourPairCapTable
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
#check reattach_saved_interval
#check levels.interval_world_replay
#check RawFourPairCapTable.actual_replays
#check RawFourPairCapTable.changed_reads_cannot_replay
#check RawFourPairCapTable.the_extra_rows

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitCapTable",
    "LogicUnity.Lanes.AstraA7.OrbitCapReplay",
    "LogicUnity.CrossRepo.RawFourPairCapTable"]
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
    logInfo m!"I1_CAP_WORLD_REPLAY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete cap world replay audit"
  logInfo m!"I1_CAP_WORLD_REPLAY_CHECKED {modules.size} {declarations.length} {theorems}"
