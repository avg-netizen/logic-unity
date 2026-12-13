import LogicUnity.CrossRepo.EffectivePolynomialVeblenExample
import Lean

open LogicUnity.CrossRepo.EffectivePolynomialVeblen
#check represent_below_top
#check represent_window
#check signedWindow_order
#check signedWindow_add
#check signedWindow_first
#check mixed_polynomial_controls
#check actual_polynomial_boundary_sites

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.PolynomialVeblenCap",
    "LogicUnity.CrossRepo.EffectivePolynomialVeblen",
    "LogicUnity.CrossRepo.EffectivePolynomialVeblenExample"]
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
    logInfo m!"I1_EFFECTIVE_POLYNOMIAL_VEBLEN_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete effective polynomial Veblen audit"
  logInfo m!"I1_EFFECTIVE_POLYNOMIAL_VEBLEN_CHECKED {modules.size} {declarations.length} {theorems}"
