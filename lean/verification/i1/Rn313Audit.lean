import LogicUnity.CrossRepo.RnSignedCovering313
import Lean

open LogicUnity.CrossRepo

#check RnWilken313.presents_rows
#check RnWilken313.agree
#check RnWilken313.successor_iff
#check RnCarlson313.pattern_iff
#check RnCarlson313.topCode_primrec
#check RnCarlson313.coord_covers
#check RnCarlson313.exact_rows
#check RnCarlson313.coord_le
#check RnCarlson313.isominimal
#check RnCarlson313.valueIs_value
#check RnCarlson313.test_computable
#check RnCarlson313.test_correct
#check RnCarlson313.transfer
#check RnSignedCovering313.forward
#check RnSignedCovering313.core_agreement
#check RnSignedCovering313.signed_comparison

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.RnWilken313, `LogicUnity.CrossRepo.RnCarlson313, `LogicUnity.CrossRepo.RnSignedCovering313] do
    let mut count : Nat := 0
    let mut thms : Nat := 0
    let some idx := env.getModuleIdx? mod | throwError "Missing import {mod}"
    for info in env.header.moduleData[idx.toNat]!.constants do
      let name := info.name
      count := count + 1
      if let .thmInfo _ := info then thms := thms+1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in {name}"
    unless thms > 0 do throwError "No theorems found in {mod}"
    logInfo m!"Checked {mod} ({count} declarations, {thms} theorems)"
