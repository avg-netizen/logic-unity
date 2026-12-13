import LogicUnity.CrossRepo.RawParametricOverlap
import Lean
open LogicUnity.CrossRepo
#check RawParametricOverlap.run_returns
#check RawParametricOverlap.run_exact
#check RawParametricOverlap.boundary_rank
#check RawParametricOverlap.unbounded_nonnative_double_overlap

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawParametricOverlap"]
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
    logInfo m!"I1_PARAMETRIC_OVERLAP_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete outside805 rank audit"
  logInfo m!"I1_PARAMETRIC_OVERLAP_CHECKED {modules.size} {declarations.length} {theorems}"
