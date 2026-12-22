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
import LogicUnity.CrossRepo.JointPinsClosureInputLimit
import LogicUnity.CrossRepo.JointPinsClosureInputTop
import LogicUnity.CrossRepo.JointPinsClosureInputFirst
import LogicUnity.CrossRepo.JointPinsClosureInputGuard
import LogicUnity.CrossRepo.JointPinsClosureInputEqual
import LogicUnity.CrossRepo.JointPinsClosureInputLower
import LogicUnity.CrossRepo.JointPinsClosureInputPair
import LogicUnity.CrossRepo.JointPinsClosureInputTest
import LogicUnity.CrossRepo.JointPinsClosureTwinGuard
import LogicUnity.CrossRepo.JointPinsClosureTwinException
import LogicUnity.CrossRepo.JointPinsClosureTwinShield
import LogicUnity.CrossRepo.JointPinsClosureTwinResponse
import LogicUnity.CrossRepo.JointPinsClosureTwinFix
import LogicUnity.CrossRepo.JointPinsClosureTwinLower
import LogicUnity.CrossRepo.JointPinsClosureTwinStamp
import LogicUnity.CrossRepo.JointPinsClosureTwinThreshold
import LogicUnity.CrossRepo.JointPinsClosureClearTail
import LogicUnity.CrossRepo.JointPinsClosureClearFrame
import LogicUnity.CrossRepo.JointPinsClosureClearStamp
import LogicUnity.CrossRepo.JointPinsClosureClearRoom
import LogicUnity.CrossRepo.JointPinsClosureTailFix
import LogicUnity.CrossRepo.JointPinsClosureTailCross
import LogicUnity.CrossRepo.JointPinsClosureTailClip
import LogicUnity.CrossRepo.JointPinsClosureTailStamp
import LogicUnity.CrossRepo.JointPinsClosureClearMark
import LogicUnity.CrossRepo.JointPinsClosureClearSupply
import LogicUnity.CrossRepo.JointPinsClosureClearPassage

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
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
    `LogicUnity.CrossRepo.JointPinsClosureSourcePassage,
    `LogicUnity.CrossRepo.JointPinsClosureInputLimit,
    `LogicUnity.CrossRepo.JointPinsClosureInputTop,
    `LogicUnity.CrossRepo.JointPinsClosureInputFirst,
    `LogicUnity.CrossRepo.JointPinsClosureInputGuard,
    `LogicUnity.CrossRepo.JointPinsClosureInputEqual,
    `LogicUnity.CrossRepo.JointPinsClosureInputLower,
    `LogicUnity.CrossRepo.JointPinsClosureInputPair,
    `LogicUnity.CrossRepo.JointPinsClosureInputTest,
    `LogicUnity.CrossRepo.JointPinsClosureTwinGuard,
    `LogicUnity.CrossRepo.JointPinsClosureTwinException,
    `LogicUnity.CrossRepo.JointPinsClosureTwinShield,
    `LogicUnity.CrossRepo.JointPinsClosureTwinResponse,
    `LogicUnity.CrossRepo.JointPinsClosureTwinFix,
    `LogicUnity.CrossRepo.JointPinsClosureTwinLower,
    `LogicUnity.CrossRepo.JointPinsClosureTwinStamp,
    `LogicUnity.CrossRepo.JointPinsClosureTwinThreshold,
    `LogicUnity.CrossRepo.JointPinsClosureClearTail,
    `LogicUnity.CrossRepo.JointPinsClosureClearFrame,
    `LogicUnity.CrossRepo.JointPinsClosureClearStamp,
    `LogicUnity.CrossRepo.JointPinsClosureClearRoom,
    `LogicUnity.CrossRepo.JointPinsClosureTailFix,
    `LogicUnity.CrossRepo.JointPinsClosureTailCross,
    `LogicUnity.CrossRepo.JointPinsClosureTailClip,
    `LogicUnity.CrossRepo.JointPinsClosureTailStamp,
    `LogicUnity.CrossRepo.JointPinsClosureClearMark,
    `LogicUnity.CrossRepo.JointPinsClosureClearSupply,
    `LogicUnity.CrossRepo.JointPinsClosureClearPassage]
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
