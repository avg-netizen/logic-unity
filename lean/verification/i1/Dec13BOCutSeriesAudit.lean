import LogicUnity.CrossRepo.BOCutSeries
import Lean
open LogicUnity.CrossRepo
#check RawPrefixRelativeRank.exists_relative
#check RawPrefixRelativeRank.Relative.attach
#check RawPrefixRelativeRank.Relative.splice
#check BOCutSeries.gain_literal
#check BOCutSeries.gain_zero
#check BOCutSeries.gain_one
#check BOCutSeries.bo_exact_series
#check BOCutSeries.calibration_at_epsilon

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.RawPrefixRelativeRank",
    "LogicUnity.CrossRepo.BOCutSeries"]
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
    logInfo m!"I1_BO_CUT_SERIES_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete relative rank and BO series audit"
  logInfo m!"I1_BO_CUT_SERIES_CHECKED {modules.size} {declarations.length} {theorems}"
