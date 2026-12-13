import LogicUnity.Lanes.AstraA7.OrbitElevenReady
import LogicUnity.Lanes.AstraA7.OrbitStackInterval
import LogicUnity.CrossRepo.RawFourPairHigherControl
import Lean
open LogicUnity.CrossRepo
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
#check Anchored.stack_interval_donor
#check Anchored.higher_ribbon_block
#check Anchored.portable_eleven_literal
#check Anchored.portable_eleven_ready
#check RawFourPairHigherControl.actual_first_prefix
#check RawFourPairHigherControl.changed_live_edge_adds_a_row

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitStackInterval",
    "LogicUnity.Lanes.AstraA7.OrbitPortableCompletion",
    "LogicUnity.Lanes.AstraA7.OrbitGenericTen",
    "LogicUnity.Lanes.AstraA7.OrbitHigherDonorRibbon",
    "LogicUnity.Lanes.AstraA7.OrbitHigherCompletion",
    "LogicUnity.Lanes.AstraA7.OrbitPortableEleven",
    "LogicUnity.Lanes.AstraA7.OrbitElevenReady",
    "LogicUnity.CrossRepo.RawFourPairHigherControl"]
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
    logInfo m!"I1_HIGHER_PORTABLE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete higher donor and literal four-pair control audit"
  logInfo m!"I1_HIGHER_PORTABLE_CHECKED {modules.size} {declarations.length} {theorems}"
