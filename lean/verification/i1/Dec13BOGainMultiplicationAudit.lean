import LogicUnity.CrossRepo.BOGainMultiplication
import Lean
open LogicUnity.CrossRepo
#check BOGainMultiplication.gain_mul_omega_le_next
#check BOGainMultiplication.gain_double_strict
#check BOGainMultiplication.bo_has_compact_rank
#check BOGainMultiplication.bo_rank_iff_same_as_gain_limit

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.BOGainMultiplication"]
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
    logInfo m!"I1_BO_GAIN_MULTIPLICATION_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete outside805 rank audit"
  logInfo m!"I1_BO_GAIN_MULTIPLICATION_CHECKED {modules.size} {declarations.length} {theorems}"
