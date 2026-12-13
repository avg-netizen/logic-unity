import LogicUnity.Lanes.AstraA7.OrbitReusableRelay
import Lean
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
#check three_ending_ready
#check relay_ending_ready
#check middle_feed_ready

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitReusableTail",
    "LogicUnity.Lanes.AstraA7.OrbitReusableThree",
    "LogicUnity.Lanes.AstraA7.OrbitReusableRelay"]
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
    logInfo m!"I1_REUSABLE_TAIL_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete reusable tail audit"
  logInfo m!"I1_REUSABLE_TAIL_CHECKED {modules.size} {declarations.length} {theorems}"
