import LogicUnity.CrossRepo.DotWilkenCubeInnerRaw
import LogicUnity.CrossRepo.DotWilkenCubeInnerWidths
import LogicUnity.CrossRepo.DotWilkenCubeInnerGeometry
import LogicUnity.CrossRepo.DotWilkenCubeInnerRooms
import LogicUnity.CrossRepo.DotWilkenCubeInnerRead
import LogicUnity.CrossRepo.DotWilkenCubeInnerSuffix
import LogicUnity.CrossRepo.DotWilkenCubeInnerBadge
import LogicUnity.CrossRepo.DotWilkenCubeInnerPacket
import LogicUnity.CrossRepo.DotWilkenCubeInnerRankRoom
import LogicUnity.CrossRepo.DotWilkenCubeInnerForward
import LogicUnity.CrossRepo.DotWilkenCubeInnerExact
import LogicUnity.CrossRepo.DotWilkenCubeInnerComplete
import LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut
import LogicUnity.CrossRepo.JointPinsClosureEdgeFlat
import LogicUnity.CrossRepo.JointPinsClosureEdgePivot
import LogicUnity.CrossRepo.JointPinsClosureEdgeKeep
import LogicUnity.CrossRepo.JointPinsClosureEdgeTest
import LogicUnity.CrossRepo.JointPinsClosureEdgeAgree

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotWilkenCubeInnerRaw,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerWidths,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerGeometry,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerRooms,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerRead,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerSuffix,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerBadge,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerPacket,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerRankRoom,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerForward,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerExact,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerComplete,
    `LogicUnity.CrossRepo.DotWilkenCubeInnerOuterCut,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeFlat,
    `LogicUnity.CrossRepo.JointPinsClosureEdgePivot,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeKeep,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeTest,
    `LogicUnity.CrossRepo.JointPinsClosureEdgeAgree]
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
