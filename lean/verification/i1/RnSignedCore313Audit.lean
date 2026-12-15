import LogicUnity.CrossRepo.RnSignedCore313
import Lean

open LogicUnity.CrossRepo

#check RnCoreConverse313.downward
#check RnCoreConverse313.exact_reflection
#check RnShift313.rigid
#check RnShift313.generatesShift
#check RnCoreConverse313.exact_return
#check RnCoreConverse313.finite_return
#check RnCoreConverse313.agreement
#check RnCoreConverse313.coreConverse
#check RnCoreConverse313.clauses
#check RnCoreConverse313.signed_comparison
#check RnCoreConverse313.wilken_comparison

#print axioms RnCoreConverse313.agreement
#print axioms RnCoreConverse313.coreConverse
#print axioms RnCoreConverse313.wilken_comparison

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.RnCoreConverse313, `LogicUnity.CrossRepo.RnShift313,
      `LogicUnity.CrossRepo.RnShiftLift313, `LogicUnity.CrossRepo.RnShiftRules313,
      `LogicUnity.CrossRepo.RnSplice313, `LogicUnity.CrossRepo.RnFiniteReturn313,
      `LogicUnity.CrossRepo.RnSignedCore313] do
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
