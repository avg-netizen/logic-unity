import LogicUnity.CrossRepo.FiniteVeblenReflectionExample
import Lean

open LogicUnity.CrossRepo.FiniteVeblenReflection
#check finite_level_coefficient_iff
#check finite_level_short_iff
#check finite_exact_cap
#check omega_level_coefficient_iff
#check levelThree_first_root_exact
#check levelFour_omega_power_index_exact
#check first_omega_root_reaches_omega_multiple

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.FiniteVeblenReflection",
    "LogicUnity.CrossRepo.FiniteVeblenReflectionExample"]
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
    logInfo m!"I1_FINITE_VEBLEN_REFLECTION_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete finite Veblen reflection audit"
  logInfo m!"I1_FINITE_VEBLEN_REFLECTION_CHECKED {modules.size} {declarations.length} {theorems}"
