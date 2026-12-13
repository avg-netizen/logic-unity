import LogicUnity.Lanes.AstraA7.OrbitAnchorConsume
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check spine_stripes_red_at14
#check Anchored.mark_child

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitAnchorExtensions",
    "LogicUnity.Lanes.AstraA7.OrbitAnchoredLayer",
    "LogicUnity.Lanes.AstraA7.OrbitAnchorConsume"]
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
    logInfo m!"I1_ANCHOR_CONSUME_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete anchored reflection consumption audit"
  logInfo m!"I1_ANCHOR_CONSUME_CHECKED {modules.size} {declarations.length} {theorems}"
