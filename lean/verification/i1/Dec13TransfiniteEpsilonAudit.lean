import LogicUnity.CrossRepo.EffectiveTransfiniteEpsilonExample
import Lean

open LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon
#check represent_below_top
#check rowOne_spec
#check eventual_signed_diagram
#check transfinite_runtime_controls

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.CrossRepo.EffectiveEpsilonAlphabet", "LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon", "LogicUnity.CrossRepo.EffectiveTransfiniteEpsilonExample"]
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
    logInfo m!"I1_TRANSFINITE_EPSILON_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete transfinite epsilon audit"
  logInfo m!"I1_TRANSFINITE_EPSILON_CHECKED {modules.size} {declarations.length} {theorems}"
