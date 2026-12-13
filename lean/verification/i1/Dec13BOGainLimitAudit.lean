import LogicUnity.CrossRepo.BOLiteralRankAlternatives
import Lean
open LogicUnity.CrossRepo
#check BOGainLimit.expand_gain_limit
#check BOGainLimit.positive_gains_mono
#check BOGainLimit.gain_limit_rank
#check BOGainSeriesValue.series_double_test
#check BOGainSeriesValue.exact_bo_rank
#check BOGainSeriesValue.exact_bo_at_epsilon_iff
#check RawIsolatedProduct.omega_pointer_rank
#check BOLiteralRankAlternatives.literal_alternatives

example : BOGainLimit.gainLimit.length=8 := by decide
example : BOLiteralRankAlternatives.gainLimitTimesOmega.length=9 := by decide

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.BOGainLimit",
    "LogicUnity.CrossRepo.BOGainSeriesValue",
    "LogicUnity.CrossRepo.RawIsolatedProduct",
    "LogicUnity.CrossRepo.BOLiteralRankAlternatives"]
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
    logInfo m!"I1_BO_GAIN_LIMIT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete BO gain-limit audit"
  logInfo m!"I1_BO_GAIN_LIMIT_CHECKED {modules.size} {declarations.length} {theorems}"
