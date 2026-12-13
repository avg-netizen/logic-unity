import LogicUnity.CrossRepo.RawFourPairTransplant
import LogicUnity.CrossRepo.RawFourPairRelay
import Lean
open LogicUnity.CrossRepo
#check RawFourPairFixture.first4_trace
#check RawFourPairTransplant.first4_children
#check RawTransplantShape.three_with_stripes
#check RawFourPairRelay.relay_red
#check RawFourPairRelay.ready_from_wider_replay

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawOpeningCertificate",
    "LogicUnity.CrossRepo.RawFourPairFixture",
    "LogicUnity.CrossRepo.RawTransplantShape",
    "LogicUnity.CrossRepo.RawFourPairTransplant",
    "LogicUnity.CrossRepo.RawFourPairRelay"]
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
    logInfo m!"I1_FOUR_RELAY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete four-pair relay audit"
  logInfo m!"I1_FOUR_RELAY_CHECKED {modules.size} {declarations.length} {theorems}"
