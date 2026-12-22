import LogicUnity.CrossRepo.RankWidthArrow
import LogicUnity.CrossRepo.RankWidthArrowCopy
import LogicUnity.CrossRepo.RankWidthArrowWrite
import LogicUnity.CrossRepo.RankWidthArrowMove
import LogicUnity.CrossRepo.RankWidthArrowPin
import LogicUnity.CrossRepo.RankWidthArrowFive
import LogicUnity.CrossRepo.RankWidthArrowBound

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.RankWidthArrow,
    `LogicUnity.CrossRepo.RankWidthArrowCopy,
    `LogicUnity.CrossRepo.RankWidthArrowWrite,
    `LogicUnity.CrossRepo.RankWidthArrowMove,
    `LogicUnity.CrossRepo.RankWidthArrowPin,
    `LogicUnity.CrossRepo.RankWidthArrowFive,
    `LogicUnity.CrossRepo.RankWidthArrowBound]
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
