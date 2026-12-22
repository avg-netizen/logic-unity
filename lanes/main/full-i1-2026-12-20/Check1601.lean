import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.RealizeCompletionDelete
import LogicUnity.CrossRepo.RealizeCompletionProjection
import LogicUnity.CrossRepo.RealizeCompletionCoordinates
import LogicUnity.CrossRepo.RealizeCompletionFiber
import LogicUnity.CrossRepo.RealizeCompletionLoaded
import LogicUnity.CrossRepo.RealizeCompletionMinimal
import LogicUnity.CrossRepo.RealizeCompletionTest
import LogicUnity.CrossRepo.RealizeCompletionRepair
import LogicUnity.CrossRepo.RealizeCompletionReword

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.RealizeTapeFront,
    `LogicUnity.CrossRepo.RealizeCompletionDelete,
    `LogicUnity.CrossRepo.RealizeCompletionProjection,
    `LogicUnity.CrossRepo.RealizeCompletionCoordinates,
    `LogicUnity.CrossRepo.RealizeCompletionFiber,
    `LogicUnity.CrossRepo.RealizeCompletionLoaded,
    `LogicUnity.CrossRepo.RealizeCompletionMinimal,
    `LogicUnity.CrossRepo.RealizeCompletionTest,
    `LogicUnity.CrossRepo.RealizeCompletionRepair,
    `LogicUnity.CrossRepo.RealizeCompletionReword]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let m := env.header.moduleData[idx.toNat]!
    let mut n : Nat := 0
    let mut t : Nat := 0
    for ci in m.constants do
      if let .axiomInfo _ := ci then throwError "Unexpected axiom {ci.name}"
      if ci.isTheorem || ci.isDefinition then
        let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
        unless extra.isEmpty do throwError "Unexpected dependency in {ci.name} {extra}"
        if ci.isTheorem then t := t+1
        n := n+1
    unless n > 0 do throwError "Empty check in {mod}"
    logInfo m!"{mod} checked {n} declarations including {t} theorems"
    total := total+n
    thms := thms+t
  logInfo m!"Passed {targets.size} modules and {total} declarations including {thms} theorems"
