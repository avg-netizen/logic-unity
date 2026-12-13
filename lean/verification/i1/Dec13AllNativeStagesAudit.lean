import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
import Lean
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
#check excess_stage_shape
#check all_native_frames
#check all_start_tapes_ranked
#print axioms all_start_tapes_ranked

example (k : ℕ) : Ranked (Stages.startTape k) := all_start_tapes_ranked k
example : Ranked (Stages.startTape 5) := all_start_tapes_ranked 5
example : Ranked (Stages.startTape 100) := all_start_tapes_ranked 100

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitColumnStageShape",
    "LogicUnity.Lanes.AstraA7.OrbitAllNativeStages"]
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
    logInfo m!"I1_ALL_NATIVE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete all native stages audit"
  logInfo m!"I1_ALL_NATIVE_CLOSURE {env.header.moduleNames.size}"
  logInfo m!"I1_ALL_NATIVE_CHECKED {modules.size} {declarations.length} {theorems}"
