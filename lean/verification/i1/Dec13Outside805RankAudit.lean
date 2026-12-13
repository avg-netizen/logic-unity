import LogicUnity.CrossRepo.RawOutside805Rank
import Lean
open LogicUnity.CrossRepo
#check RawDoubleOverlapPairs.run_returns
#check RawDoubleOverlapPairs.run_exact_rank
#check RawOutside805Rank.outside805_exact_rank
#print axioms RawOutside805Rank.outside805_exact_rank

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawDoubleOverlapPairs",
    "LogicUnity.CrossRepo.RawOutside805Rank"]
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
    logInfo m!"I1_OUTSIDE805_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete outside805 rank audit"
  logInfo m!"I1_OUTSIDE805_CHECKED {modules.size} {declarations.length} {theorems}"
