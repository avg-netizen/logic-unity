import LogicUnity.CrossRepo.EffectiveEpsilonCoreExample
import LogicUnity.CrossRepo.EffectiveIndexedCapsExample
import Lean

#check LogicUnity.CrossRepo.EffectiveEpsilonCore.eventual_signed_diagram
#check LogicUnity.CrossRepo.EffectiveEpsilonCore.represent_below_top
#check LogicUnity.CrossRepo.EffectiveEpsilonCore.rowOne_spec
#check LogicUnity.CrossRepo.EffectiveIndexedCaps.exact_cap_for_coded_index
#check LogicUnity.CrossRepo.EffectiveIndexedCaps.doubleRowCheck_spec

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.CrossRepo.EffectiveEpsilonCore", "LogicUnity.CrossRepo.EffectiveEpsilonCoreExample", "LogicUnity.CrossRepo.EffectiveIndexedCaps", "LogicUnity.CrossRepo.EffectiveIndexedCapsExample"]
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
    logInfo m!"I1_EFFECTIVE_EPSILON_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete effective epsilon audit"
  logInfo m!"I1_EFFECTIVE_EPSILON_CHECKED {modules.size} {declarations.length} {theorems}"
