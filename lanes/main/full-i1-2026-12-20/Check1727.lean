import LogicUnity.CrossRepo.DotWilkenCubeOuterRaw
import LogicUnity.CrossRepo.DotWilkenCubeOuterTail
import LogicUnity.CrossRepo.DotWilkenCubeOuterCaps
import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenCubeOuterBound
import LogicUnity.CrossRepo.DotWilkenCubeOuterCell
import LogicUnity.CrossRepo.DotWilkenCubeOuterWide
import LogicUnity.CrossRepo.DotWilkenCubeOuterReadPrefix
import LogicUnity.CrossRepo.DotWilkenCubeOuterGrid
import LogicUnity.CrossRepo.DotWilkenCubeOuterPrefix
import LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
import LogicUnity.CrossRepo.DotWilkenCubeOuterFan
import LogicUnity.CrossRepo.DotWilkenCubeOuterBadge
import LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer
import LogicUnity.CrossRepo.DotWilkenCubeOuterClosed
import LogicUnity.CrossRepo.DotWilkenCubeOuterPacket
import LogicUnity.CrossRepo.DotWilkenCubeOuterRankRoom
import LogicUnity.CrossRepo.DotWilkenCubeOuterForward
import LogicUnity.CrossRepo.DotWilkenCubeOuterExact
import LogicUnity.CrossRepo.DotWilkenCubeOuterArithmetic
import LogicUnity.CrossRepo.DotWilkenCubeOuterLocation
import LogicUnity.CrossRepo.DotWilkenCubeOuterComplete
import LogicUnity.CrossRepo.DotWilkenCubeOuterLeadingCut
import LogicUnity.CrossRepo.JointPinsClosureEdgeFlat
import LogicUnity.CrossRepo.JointPinsClosureSiblingPins
import LogicUnity.CrossRepo.JointPinsClosureSiblingMark
import LogicUnity.CrossRepo.JointPinsClosureSpineTail
import LogicUnity.CrossRepo.JointPinsClosureSpineRise
import LogicUnity.CrossRepo.JointPinsClosureSpinePin
import LogicUnity.CrossRepo.JointPinsClosureSpineTests
import LogicUnity.CrossRepo.JointPinsClosureSpineLower
import LogicUnity.CrossRepo.JointPinsClosureSpineFirst
import LogicUnity.CrossRepo.JointPinsClosureSpineBlock
import LogicUnity.CrossRepo.JointPinsClosureEdgePivot
import LogicUnity.CrossRepo.JointPinsClosureEdgeKeep
import LogicUnity.CrossRepo.JointPinsClosureEdgeTest
import LogicUnity.CrossRepo.JointPinsClosureEdgeAgree
import LogicUnity.CrossRepo.JointPinsClosureEdgeChild
import LogicUnity.CrossRepo.JointPinsClosureEdgeWindow
import LogicUnity.CrossRepo.JointPinsClosureEdgeAnchor
import LogicUnity.CrossRepo.JointPinsClosureEdgeBuild
import LogicUnity.CrossRepo.JointPinsClosureEdgeInduction
import LogicUnity.CrossRepo.JointPinsClosureEdgePassage
import LogicUnity.CrossRepo.JointPinsClosureSource
import LogicUnity.CrossRepo.JointPinsClosureSourceTail
import LogicUnity.CrossRepo.JointPinsClosureSourceStop
import LogicUnity.CrossRepo.JointPinsClosureSourceStamp
import LogicUnity.CrossRepo.JointPinsClosureSourcePivot
import LogicUnity.CrossRepo.JointPinsClosureSourceRow
import LogicUnity.CrossRepo.JointPinsClosureSourceFixed
import LogicUnity.CrossRepo.JointPinsClosureSourceChild
import LogicUnity.CrossRepo.JointPinsClosureSourceWindow
import LogicUnity.CrossRepo.JointPinsClosureSourceAnchor
import LogicUnity.CrossRepo.JointPinsClosureSourceBuild
import LogicUnity.CrossRepo.JointPinsClosureSourcePassage

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotWilkenCubeOuterRaw,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterTail,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterCaps,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterRoom,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterBound,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterCell,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterWide,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterReadPrefix,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterGrid,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterPrefix,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterFan,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterBadge,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterTransfer,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterClosed,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterPacket,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterRankRoom,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterForward,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterExact,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterArithmetic,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterLocation,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterComplete,
    `LogicUnity.CrossRepo.DotWilkenCubeOuterLeadingCut,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeFlat,
    `LogicUnity.CrossRepo.JointPinsClosureSiblingPins,
    `LogicUnity.CrossRepo.JointPinsClosureSiblingMark,
    `LogicUnity.CrossRepo.JointPinsClosureSpineTail,
    `LogicUnity.CrossRepo.JointPinsClosureSpineRise,
    `LogicUnity.CrossRepo.JointPinsClosureSpinePin,
    `LogicUnity.CrossRepo.JointPinsClosureSpineTests,
    `LogicUnity.CrossRepo.JointPinsClosureSpineLower,
    `LogicUnity.CrossRepo.JointPinsClosureSpineFirst,
    `LogicUnity.CrossRepo.JointPinsClosureSpineBlock,
    `LogicUnity.CrossRepo.JointPinsClosureEdgePivot,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeKeep,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeTest,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeAgree,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeChild,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeWindow,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeAnchor,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeBuild,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeInduction,
    `LogicUnity.CrossRepo.JointPinsClosureEdgePassage,
    `LogicUnity.CrossRepo.JointPinsClosureSource,
    `LogicUnity.CrossRepo.JointPinsClosureSourceTail,
    `LogicUnity.CrossRepo.JointPinsClosureSourceStop,
    `LogicUnity.CrossRepo.JointPinsClosureSourceStamp,
    `LogicUnity.CrossRepo.JointPinsClosureSourcePivot,
    `LogicUnity.CrossRepo.JointPinsClosureSourceRow,
    `LogicUnity.CrossRepo.JointPinsClosureSourceFixed,
    `LogicUnity.CrossRepo.JointPinsClosureSourceChild,
    `LogicUnity.CrossRepo.JointPinsClosureSourceWindow,
    `LogicUnity.CrossRepo.JointPinsClosureSourceAnchor,
    `LogicUnity.CrossRepo.JointPinsClosureSourceBuild,
    `LogicUnity.CrossRepo.JointPinsClosureSourcePassage]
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
