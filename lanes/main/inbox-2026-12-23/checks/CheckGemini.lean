import LogicUnity.CrossRepo.GeminiClosureI
import LogicUnity.CrossRepo.GeminiClosureIRound2
import LogicUnity.CrossRepo.GeminiCrossRootAllPlain
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
import LogicUnity.CrossRepo.GeminiCrossRootLiftOrd
import LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2
import LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms
import LogicUnity.CrossRepo.GeminiCrossRootLowerBound2
import LogicUnity.CrossRepo.GeminiCrossRootMstar
import LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds
import LogicUnity.CrossRepo.GeminiCrossRootNestedPtr
import LogicUnity.CrossRepo.GeminiCrossRootNonExprParts
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide2
import LogicUnity.CrossRepo.GeminiCrossRootRowOrder
import LogicUnity.CrossRepo.GeminiCrossRootRowsReader
import LogicUnity.CrossRepo.GeminiCrossRootTwoCuts
import LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader
import LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps
import LogicUnity.CrossRepo.GeminiEClosureHorizon
import LogicUnity.CrossRepo.GeminiEClosurePinAndSucc
import LogicUnity.CrossRepo.GeminiFirstLimitBlock
import LogicUnity.CrossRepo.GeminiMixedMinimaResidual2
import LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse
import LogicUnity.CrossRepo.GeminiRankNoSuccCollapse
import LogicUnity.CrossRepo.GeminiRankWidthFiveCompression
import LogicUnity.CrossRepo.GeminiRankWidthThreshold
import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2
import LogicUnity.CrossRepo.GeminiTrackALimitExact
import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.GeminiWitnessForwardBand
import LogicUnity.CrossRepo.GeminiWitnessForwardContest
import LogicUnity.CrossRepo.GeminiWitnessForwardRaised
import LogicUnity.CrossRepo.GeminiWitnessForwardSpine
import LogicUnity.CrossRepo.JointPinsClosureHorizonOmega

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.GeminiClosureI,
    `LogicUnity.CrossRepo.GeminiClosureIRound2,
    `LogicUnity.CrossRepo.GeminiCrossRootAllPlain,
    `LogicUnity.CrossRepo.GeminiCrossRootCompareGap,
    `LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks,
    `LogicUnity.CrossRepo.GeminiCrossRootLiftOrd,
    `LogicUnity.CrossRepo.GeminiCrossRootLiftOrdV2,
    `LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms,
    `LogicUnity.CrossRepo.GeminiCrossRootLowerBound2,
    `LogicUnity.CrossRepo.GeminiCrossRootMstar,
    `LogicUnity.CrossRepo.GeminiCrossRootNavFuelBounds,
    `LogicUnity.CrossRepo.GeminiCrossRootNestedPtr,
    `LogicUnity.CrossRepo.GeminiCrossRootNonExprParts,
    `LogicUnity.CrossRepo.GeminiCrossRootRestDecide,
    `LogicUnity.CrossRepo.GeminiCrossRootRestDecide2,
    `LogicUnity.CrossRepo.GeminiCrossRootRowOrder,
    `LogicUnity.CrossRepo.GeminiCrossRootRowsReader,
    `LogicUnity.CrossRepo.GeminiCrossRootTwoCuts,
    `LogicUnity.CrossRepo.GeminiCrossRootUninscribedReader,
    `LogicUnity.CrossRepo.GeminiCrossRootUninscribedSteps,
    `LogicUnity.CrossRepo.GeminiEClosureHorizon,
    `LogicUnity.CrossRepo.GeminiEClosurePinAndSucc,
    `LogicUnity.CrossRepo.GeminiFirstLimitBlock,
    `LogicUnity.CrossRepo.GeminiMixedMinimaResidual2,
    `LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse,
    `LogicUnity.CrossRepo.GeminiRankNoSuccCollapse,
    `LogicUnity.CrossRepo.GeminiRankWidthFiveCompression,
    `LogicUnity.CrossRepo.GeminiRankWidthThreshold,
    `LogicUnity.CrossRepo.GeminiRankWidthW,
    `LogicUnity.CrossRepo.GeminiRecoverSelfAppAtlas,
    `LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers,
    `LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2,
    `LogicUnity.CrossRepo.GeminiTrackALimitExact,
    `LogicUnity.CrossRepo.GeminiTrackALimitExact2,
    `LogicUnity.CrossRepo.GeminiWitnessForwardBand,
    `LogicUnity.CrossRepo.GeminiWitnessForwardContest,
    `LogicUnity.CrossRepo.GeminiWitnessForwardRaised,
    `LogicUnity.CrossRepo.GeminiWitnessForwardSpine,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonOmega]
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
