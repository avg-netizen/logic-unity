import LogicUnity.CrossRepo.BOErasedGain
import Lean

open LogicUnity.CrossRepo
#check RawFrozenSuffixCopy.copy_at_inflation
#check RawFrozenSuffixCopy.iterate_at_cut
#check RawFrozenSuffixCopy.completion_at_cut
#check RawFrozenSuffixCopy.high_moves_at_cut
#check RawFrozenSuffixCopy.raw_step_at_cut
#check RawFrozenSuffixCopy.rank_iff_cut_erasure
#check BOErasedGain.gain_at_standard_base

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawFrozenSuffixCopy",
    "LogicUnity.CrossRepo.RawFrozenSuffixExpand",
    "LogicUnity.CrossRepo.RawFrozenSuffixCompletion",
    "LogicUnity.CrossRepo.RawFrozenSuffixMoves",
    "LogicUnity.CrossRepo.RawFrozenSuffixStep",
    "LogicUnity.CrossRepo.RawFrozenSuffixRank",
    "LogicUnity.CrossRepo.BOErasedGain"]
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
    logInfo m!"I1_BO_ERASED_GAIN_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete frozen suffix and BO gain audit"
  logInfo m!"I1_BO_ERASED_GAIN_CHECKED {modules.size} {declarations.length} {theorems}"
