import LogicUnity.CrossRepo.RnWilkenLandmarks
import LogicUnity.CrossRepo.RnWilkenLandmarksSibling
import LogicUnity.CrossRepo.RnRootKExact
import LogicUnity.CrossRepo.RnRootKStep
import LogicUnity.CrossRepo.Gain2KPrimeLower
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in [`LogicUnity.CrossRepo.RnWilkenLandmarks,
      `LogicUnity.CrossRepo.RnWilkenLandmarksSibling,
      `LogicUnity.CrossRepo.RnRootKExact,
      `LogicUnity.CrossRepo.RnRootKStep,
      `LogicUnity.CrossRepo.Gain2KPrimeLower] do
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
