import LogicUnity.CrossRepo.CodexIClosureFailure
import LogicUnity.CrossRepo.CodexIClosureGate
import LogicUnity.CrossRepo.CodexIClosureOne
import LogicUnity.CrossRepo.CodexIClosureMatrix
import LogicUnity.CrossRepo.CodexIClosureSparse
import LogicUnity.CrossRepo.CodexSevenFrontier
import LogicUnity.CrossRepo.CodexMixedDecFloor
import LogicUnity.CrossRepo.CodexMatrixDecHeight
import LogicUnity.CrossRepo.CodexEClosureAbsorption
import LogicUnity.CrossRepo.CodexSeedTailChains
import LogicUnity.CrossRepo.CodexSeedTailAtlas
import LogicUnity.CrossRepo.CodexCross37
import LogicUnity.CrossRepo.CodexRecoverDecJump
import LogicUnity.CrossRepo.CodexRow33Strand
import LogicUnity.CrossRepo.CodexEClosureMinimum
import LogicUnity.CrossRepo.CodexIClosureOneTail
import LogicUnity.CrossRepo.CodexIClosureWide
import LogicUnity.CrossRepo.CodexEClosureBarriers
import LogicUnity.CrossRepo.CodexIClosureResult
import LogicUnity.CrossRepo.CodexEClosurePins
import LogicUnity.CrossRepo.CodexIClosureIteration
import LogicUnity.CrossRepo.CodexEClosureCubic
import LogicUnity.CrossRepo.CodexIClosureSummary
import LogicUnity.CrossRepo.CodexEClosureResidual
import LogicUnity.CrossRepo.CodexCrossRelay
import LogicUnity.CrossRepo.CodexSeedOvershoot
import LogicUnity.CrossRepo.CodexUpper33Stars
import LogicUnity.CrossRepo.CodexRecoverWindow

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.CodexIClosureFailure,
    `LogicUnity.CrossRepo.CodexIClosureGate,
    `LogicUnity.CrossRepo.CodexIClosureOne,
    `LogicUnity.CrossRepo.CodexIClosureMatrix,
    `LogicUnity.CrossRepo.CodexIClosureSparse,
    `LogicUnity.CrossRepo.CodexSevenFrontier,
    `LogicUnity.CrossRepo.CodexMixedDecFloor,
    `LogicUnity.CrossRepo.CodexMatrixDecHeight,
    `LogicUnity.CrossRepo.CodexEClosureAbsorption,
    `LogicUnity.CrossRepo.CodexSeedTailChains,
    `LogicUnity.CrossRepo.CodexSeedTailAtlas,
    `LogicUnity.CrossRepo.CodexCross37,
    `LogicUnity.CrossRepo.CodexRecoverDecJump,
    `LogicUnity.CrossRepo.CodexRow33Strand,
    `LogicUnity.CrossRepo.CodexEClosureMinimum,
    `LogicUnity.CrossRepo.CodexIClosureOneTail,
    `LogicUnity.CrossRepo.CodexIClosureWide,
    `LogicUnity.CrossRepo.CodexEClosureBarriers,
    `LogicUnity.CrossRepo.CodexIClosureResult,
    `LogicUnity.CrossRepo.CodexEClosurePins,
    `LogicUnity.CrossRepo.CodexIClosureIteration,
    `LogicUnity.CrossRepo.CodexEClosureCubic,
    `LogicUnity.CrossRepo.CodexIClosureSummary,
    `LogicUnity.CrossRepo.CodexEClosureResidual,
    `LogicUnity.CrossRepo.CodexCrossRelay,
    `LogicUnity.CrossRepo.CodexSeedOvershoot,
    `LogicUnity.CrossRepo.CodexUpper33Stars,
    `LogicUnity.CrossRepo.CodexRecoverWindow]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let m := env.header.moduleData[idx.toNat]!
    let mut n : Nat := 0
    let mut t : Nat := 0
    for ci in m.constants do
      if let .axiomInfo _ := ci then throwError "Unexpected axiom {ci.name}"
      if ci.isTheorem || ci.isDefinition || (ci matches .opaqueInfo _) then
        let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
        unless extra.isEmpty do throwError "Unexpected dependency in {ci.name} {extra}"
        if ci.isTheorem then t := t+1
        n := n+1
    unless n > 0 do throwError "Empty check in {mod}"
    logInfo m!"{mod} checked {n} declarations including {t} theorems"
    total := total+n
    thms := thms+t
  logInfo m!"Passed {targets.size} modules and {total} declarations including {thms} theorems"
