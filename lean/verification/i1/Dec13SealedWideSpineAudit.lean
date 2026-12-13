import LogicUnity.Lanes.AstraA7.OrbitThreePairSpineReady
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check RawThreePairFirst.moved_wide_face
#check sealed_wide_allows
#check all_stripes_red_at_early_capsule

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawThreePairMovedCapsule",
    "LogicUnity.Lanes.AstraA7.OrbitSealedWide",
    "LogicUnity.Lanes.AstraA7.OrbitThreePairSpineReady"]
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
    logInfo m!"I1_SEALED_WIDE_SPINE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete sealed wide and stripe spine audit"
  logInfo m!"I1_SEALED_WIDE_SPINE_CHECKED {modules.size} {declarations.length} {theorems}"
