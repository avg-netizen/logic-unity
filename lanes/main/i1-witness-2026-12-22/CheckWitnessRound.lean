import LogicUnity.CrossRepo.RealizeCompletionForceLock
import LogicUnity.CrossRepo.RealizeCompletionForceReverse
import LogicUnity.CrossRepo.RealizeCompletionReverseWords
import LogicUnity.CrossRepo.RealizeCompletionReversePins
import LogicUnity.CrossRepo.RealizeCompletionReverseStem
import LogicUnity.CrossRepo.RealizeCompletionReverseTape
import LogicUnity.CrossRepo.RealizeCompletionReverseStretch
import LogicUnity.CrossRepo.RealizeCompletionReverseFixed
import LogicUnity.CrossRepo.RealizeCompletionReverseProof
import LogicUnity.CrossRepo.RealizeCompletionReverseSweep
import LogicUnity.CrossRepo.RealizeCompletionCollected
import LogicUnity.CrossRepo.RealizeCompletionSettledLabels
import LogicUnity.CrossRepo.RealizeCompletionRecoverFront
import LogicUnity.CrossRepo.RealizeCompletionLabelSize
import LogicUnity.CrossRepo.RealizeCompletionLabelWords
import LogicUnity.CrossRepo.RealizeCompletionLabelAgree
import LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice
import LogicUnity.CrossRepo.RealizeCompletionRaisedActions
import LogicUnity.CrossRepo.RealizeCompletionRaisedBound
import LogicUnity.CrossRepo.RealizeCompletionRaisedRigidity
import LogicUnity.CrossRepo.RealizeCompletionRaisedPrefix
import LogicUnity.CrossRepo.RealizeCompletionRaisedPost
import LogicUnity.CrossRepo.RealizeCompletionRaisedFront
import LogicUnity.CrossRepo.RealizeCompletionRaisedVerdict
import LogicUnity.CrossRepo.RealizeCompletionRaisedChoice
import LogicUnity.CrossRepo.RealizeCompletionRaisedCriterion
import LogicUnity.CrossRepo.RealizeCompletionRaisedBarrier
import LogicUnity.CrossRepo.RealizeCompletionRaisedCrossing
import LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary
import LogicUnity.CrossRepo.RealizeCompletionRaisedResidue
import LogicUnity.CrossRepo.RealizeCompletionRaisedCell
import LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic
import LogicUnity.CrossRepo.RealizeCompletionRaisedShift
import LogicUnity.CrossRepo.RealizeCompletionRaisedInterval
import LogicUnity.CrossRepo.RealizeCompletionRaisedRecord
import LogicUnity.CrossRepo.RealizeCompletionRaisedLatest
import LogicUnity.CrossRepo.RealizeCompletionRaisedDigits
import LogicUnity.CrossRepo.RealizeCompletionRaisedSplit
import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent
import LogicUnity.CrossRepo.RealizeCompletionRaisedRecurring
import LogicUnity.CrossRepo.RealizeCompletionRaisedScale
import LogicUnity.CrossRepo.RealizeCompletionRaisedLayout
import LogicUnity.CrossRepo.RealizeCompletionRaisedAlternatives
import LogicUnity.CrossRepo.RealizeCompletionRaisedEarly
import LogicUnity.CrossRepo.RealizeCompletionRaisedSpare
import LogicUnity.CrossRepo.RealizeCompletionRaisedPattern
import LogicUnity.CrossRepo.RealizeCompletionRaisedOrder
import LogicUnity.CrossRepo.RealizeCompletionRaisedContest
import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.RealizeCompletionForceLock,
    `LogicUnity.CrossRepo.RealizeCompletionForceReverse,
    `LogicUnity.CrossRepo.RealizeCompletionReverseWords,
    `LogicUnity.CrossRepo.RealizeCompletionReversePins,
    `LogicUnity.CrossRepo.RealizeCompletionReverseStem,
    `LogicUnity.CrossRepo.RealizeCompletionReverseTape,
    `LogicUnity.CrossRepo.RealizeCompletionReverseStretch,
    `LogicUnity.CrossRepo.RealizeCompletionReverseFixed,
    `LogicUnity.CrossRepo.RealizeCompletionReverseProof,
    `LogicUnity.CrossRepo.RealizeCompletionReverseSweep,
    `LogicUnity.CrossRepo.RealizeCompletionCollected,
    `LogicUnity.CrossRepo.RealizeCompletionSettledLabels,
    `LogicUnity.CrossRepo.RealizeCompletionRecoverFront,
    `LogicUnity.CrossRepo.RealizeCompletionLabelSize,
    `LogicUnity.CrossRepo.RealizeCompletionLabelWords,
    `LogicUnity.CrossRepo.RealizeCompletionLabelAgree,
    `LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedActions,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedBound,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRigidity,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPrefix,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPost,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedFront,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedVerdict,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedChoice,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCriterion,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedBarrier,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCrossing,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedResidue,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCell,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedShift,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedInterval,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRecord,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedLatest,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedDigits,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedSplit,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRecurring,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedScale,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedLayout,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedAlternatives,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedEarly,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedSpare,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPattern,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedOrder,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedContest,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedWindow]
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
