import LogicUnity.CrossRepo.ImageCoreExchangeProfiles
import LogicUnity.CrossRepo.ImageCoreExchangeUniform
import LogicUnity.CrossRepo.ImageCoreExchangeWindows
import LogicUnity.CrossRepo.ImageCoreExchangeQuantifiers
import LogicUnity.CrossRepo.ImageCoreExchangeTables
import LogicUnity.CrossRepo.ImageCoreExchangeRelabel
import LogicUnity.CrossRepo.ImageCoreExchangeBudget
import LogicUnity.CrossRepo.ImageCoreExchangeRounds
import LogicUnity.CrossRepo.ImageCoreExchangeReflect
import LogicUnity.CrossRepo.ImageCoreExchangeApprox
import LogicUnity.CrossRepo.ImageCoreExchangeAllRoofs
import LogicUnity.CrossRepo.ImageCoreExchangeCriterion

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.ImageCoreExchangeProfiles,
    `LogicUnity.CrossRepo.ImageCoreExchangeUniform,
    `LogicUnity.CrossRepo.ImageCoreExchangeWindows,
    `LogicUnity.CrossRepo.ImageCoreExchangeQuantifiers,
    `LogicUnity.CrossRepo.ImageCoreExchangeTables,
    `LogicUnity.CrossRepo.ImageCoreExchangeRelabel,
    `LogicUnity.CrossRepo.ImageCoreExchangeBudget,
    `LogicUnity.CrossRepo.ImageCoreExchangeRounds,
    `LogicUnity.CrossRepo.ImageCoreExchangeReflect,
    `LogicUnity.CrossRepo.ImageCoreExchangeApprox,
    `LogicUnity.CrossRepo.ImageCoreExchangeAllRoofs,
    `LogicUnity.CrossRepo.ImageCoreExchangeCriterion]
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
