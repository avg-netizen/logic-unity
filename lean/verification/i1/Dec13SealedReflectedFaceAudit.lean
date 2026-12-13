import LogicUnity.Lanes.AstraA7.OrbitSealedFace
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check sampled_capsule_read
#check RawThreePairFirst.same_anchors_different_wide_write
#check reflected_mark_needs_its_earlier_capsule
#check sealed_mark14_wide_face_rule

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawThreePairCapsuleControl",
    "LogicUnity.Lanes.AstraA7.OrbitSealedRead",
    "LogicUnity.Lanes.AstraA7.OrbitSealedSpine",
    "LogicUnity.Lanes.AstraA7.OrbitSealedFace"]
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
    logInfo m!"I1_SEALED_REFLECTED_FACE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_SEALED_REFLECTED_FACE_CHECKED {modules.size} {declarations.length} {theorems}"
