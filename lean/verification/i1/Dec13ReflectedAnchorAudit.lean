import LogicUnity.Lanes.AstraA7.OrbitReflectedSpine
import Lean
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check anchor_reflected_replay
#check anchor_rich_from_projected_face
#check actual_three_nested_reflected_faces
#check actual_face24_root_pair_reopens

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitCuts",
    "LogicUnity.Lanes.AstraA7.OrbitReflectedAnchor",
    "LogicUnity.Lanes.AstraA7.OrbitReflectedSpine"]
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
    logInfo m!"I1_REFLECTED_ANCHOR_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_REFLECTED_ANCHOR_CHECKED {modules.size} {declarations.length} {theorems}"
