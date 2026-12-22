import LogicUnity.CrossRepo.RankLinkedDiagonal
import LogicUnity.CrossRepo.RankLinkedIteration
import LogicUnity.CrossRepo.RankLinkedMovement
import LogicUnity.CrossRepo.RankLinkedReflection
import LogicUnity.CrossRepo.RankLinkedDerivative
import LogicUnity.CrossRepo.RankLinkedFrame
import LogicUnity.CrossRepo.RankLinkedCoefficient
import LogicUnity.CrossRepo.RankLinkedExtend
import LogicUnity.CrossRepo.RankLinkedPosition
import LogicUnity.CrossRepo.RankLinkedLarge
import LogicUnity.CrossRepo.RankLinkedBounds

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.RankLinkedDiagonal,
    `LogicUnity.CrossRepo.RankLinkedIteration,
    `LogicUnity.CrossRepo.RankLinkedMovement,
    `LogicUnity.CrossRepo.RankLinkedReflection,
    `LogicUnity.CrossRepo.RankLinkedDerivative,
    `LogicUnity.CrossRepo.RankLinkedFrame,
    `LogicUnity.CrossRepo.RankLinkedCoefficient,
    `LogicUnity.CrossRepo.RankLinkedExtend,
    `LogicUnity.CrossRepo.RankLinkedPosition,
    `LogicUnity.CrossRepo.RankLinkedLarge,
    `LogicUnity.CrossRepo.RankLinkedBounds]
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
