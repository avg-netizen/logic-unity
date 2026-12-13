import LogicUnity.CrossRepo.RawDoubleOverlapReplay
import LogicUnity.CrossRepo.RawNativeFamilyBoundary
import Lean
open LogicUnity.CrossRepo
#check RawColumnModes.all_rows_columns
#check RawColumnModes.unseparated_cuts
#check RawDoubleOverlapReplay.double_overlap_replay
#check RawNativeFamilyBoundary.outside_not_native

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitColumnReplay",
    "LogicUnity.CrossRepo.RawColumnModes",
    "LogicUnity.CrossRepo.RawNativeFamilyBoundary",
    "LogicUnity.CrossRepo.RawDoubleOverlapReplay"]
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
    logInfo m!"I1_DOUBLE_OVERLAP_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete double-overlap audit"
  logInfo m!"I1_DOUBLE_OVERLAP_CHECKED {modules.size} {declarations.length} {theorems}"
