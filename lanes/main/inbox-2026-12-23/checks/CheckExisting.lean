import LogicUnity.CrossRepo.ClaudeRank2Linked
import LogicUnity.CrossRepo.ClaudeRank2Sum
import LogicUnity.CrossRepo.ClosureEStraddle
import LogicUnity.CrossRepo.GeminiFiniteProofL1
import LogicUnity.CrossRepo.GeminiFiniteProofL2
import LogicUnity.CrossRepo.GeminiFiniteProofS2
import LogicUnity.CrossRepo.GeminiFiniteProofWired
import LogicUnity.CrossRepo.JointPinsClosureHorizonCover
import LogicUnity.CrossRepo.JointPinsClosureHorizonExact
import LogicUnity.CrossRepo.JointPinsClosureHorizonFar
import LogicUnity.CrossRepo.JointPinsClosureHorizonLayer
import LogicUnity.CrossRepo.JointPinsClosureHorizonStop
import LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
import LogicUnity.CrossRepo.JointPinsClosureSkipExtend
import LogicUnity.CrossRepo.OpusRankWidthMove
import LogicUnity.CrossRepo.RealizeCompletionCollected
import LogicUnity.CrossRepo.RealizeCompletionLabelAgree
import LogicUnity.CrossRepo.RealizeCompletionLabelSize
import LogicUnity.CrossRepo.RealizeCompletionLabelWords
import LogicUnity.CrossRepo.RealizeCompletionRaisedActions
import LogicUnity.CrossRepo.RealizeCompletionRaisedAlternatives
import LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic
import LogicUnity.CrossRepo.RealizeCompletionRaisedBarrier
import LogicUnity.CrossRepo.RealizeCompletionRaisedBound
import LogicUnity.CrossRepo.RealizeCompletionRaisedCell
import LogicUnity.CrossRepo.RealizeCompletionRaisedChoice
import LogicUnity.CrossRepo.RealizeCompletionRaisedContest
import LogicUnity.CrossRepo.RealizeCompletionRaisedCriterion
import LogicUnity.CrossRepo.RealizeCompletionRaisedCrossing
import LogicUnity.CrossRepo.RealizeCompletionRaisedDigits
import LogicUnity.CrossRepo.RealizeCompletionRaisedEarly
import LogicUnity.CrossRepo.RealizeCompletionRaisedFront
import LogicUnity.CrossRepo.RealizeCompletionRaisedInterval
import LogicUnity.CrossRepo.RealizeCompletionRaisedLatest
import LogicUnity.CrossRepo.RealizeCompletionRaisedLayout
import LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary
import LogicUnity.CrossRepo.RealizeCompletionRaisedOrder
import LogicUnity.CrossRepo.RealizeCompletionRaisedPattern
import LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent
import LogicUnity.CrossRepo.RealizeCompletionRaisedPost
import LogicUnity.CrossRepo.RealizeCompletionRaisedPrefix
import LogicUnity.CrossRepo.RealizeCompletionRaisedRecord
import LogicUnity.CrossRepo.RealizeCompletionRaisedRecurring
import LogicUnity.CrossRepo.RealizeCompletionRaisedResidue
import LogicUnity.CrossRepo.RealizeCompletionRaisedRigidity
import LogicUnity.CrossRepo.RealizeCompletionRaisedScale
import LogicUnity.CrossRepo.RealizeCompletionRaisedShift
import LogicUnity.CrossRepo.RealizeCompletionRaisedSpare
import LogicUnity.CrossRepo.RealizeCompletionRaisedSplit
import LogicUnity.CrossRepo.RealizeCompletionRaisedVerdict
import LogicUnity.CrossRepo.RealizeCompletionRaisedWindow
import LogicUnity.CrossRepo.RealizeCompletionRecoverFront
import LogicUnity.CrossRepo.RealizeCompletionReverseFixed
import LogicUnity.CrossRepo.RealizeCompletionReverseProof
import LogicUnity.CrossRepo.RealizeCompletionReverseStem
import LogicUnity.CrossRepo.RealizeCompletionReverseStretch
import LogicUnity.CrossRepo.RealizeCompletionReverseSweep
import LogicUnity.CrossRepo.RealizeCompletionReverseTape
import LogicUnity.CrossRepo.RealizeCompletionSettledLabels
import LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice
import LogicUnity.CrossRepo.RoadMixedMinimaAnchor
import LogicUnity.CrossRepo.RoadMixedMinimaLeftover
import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.ClaudeRank2Linked,
    `LogicUnity.CrossRepo.ClaudeRank2Sum,
    `LogicUnity.CrossRepo.ClosureEStraddle,
    `LogicUnity.CrossRepo.GeminiFiniteProofL1,
    `LogicUnity.CrossRepo.GeminiFiniteProofL2,
    `LogicUnity.CrossRepo.GeminiFiniteProofS2,
    `LogicUnity.CrossRepo.GeminiFiniteProofWired,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonCover,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonExact,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonFar,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonLayer,
    `LogicUnity.CrossRepo.JointPinsClosureHorizonStop,
    `LogicUnity.CrossRepo.JointPinsClosureLimitHorizon,
    `LogicUnity.CrossRepo.JointPinsClosureSkipExtend,
    `LogicUnity.CrossRepo.OpusRankWidthMove,
    `LogicUnity.CrossRepo.RealizeCompletionCollected,
    `LogicUnity.CrossRepo.RealizeCompletionLabelAgree,
    `LogicUnity.CrossRepo.RealizeCompletionLabelSize,
    `LogicUnity.CrossRepo.RealizeCompletionLabelWords,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedActions,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedAlternatives,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedArithmetic,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedBarrier,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedBound,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCell,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedChoice,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedContest,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCriterion,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedCrossing,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedDigits,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedEarly,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedFront,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedInterval,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedLatest,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedLayout,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedOrder,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPattern,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPersistent,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPost,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedPrefix,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRecord,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRecurring,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedResidue,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedRigidity,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedScale,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedShift,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedSpare,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedSplit,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedVerdict,
    `LogicUnity.CrossRepo.RealizeCompletionRaisedWindow,
    `LogicUnity.CrossRepo.RealizeCompletionRecoverFront,
    `LogicUnity.CrossRepo.RealizeCompletionReverseFixed,
    `LogicUnity.CrossRepo.RealizeCompletionReverseProof,
    `LogicUnity.CrossRepo.RealizeCompletionReverseStem,
    `LogicUnity.CrossRepo.RealizeCompletionReverseStretch,
    `LogicUnity.CrossRepo.RealizeCompletionReverseSweep,
    `LogicUnity.CrossRepo.RealizeCompletionReverseTape,
    `LogicUnity.CrossRepo.RealizeCompletionSettledLabels,
    `LogicUnity.CrossRepo.RealizeTapePointwiseSharpPrice,
    `LogicUnity.CrossRepo.RoadMixedMinimaAnchor,
    `LogicUnity.CrossRepo.RoadMixedMinimaLeftover,
    `LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns]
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
