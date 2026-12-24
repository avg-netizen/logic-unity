import LogicUnity.CrossRepo.DotEClosureAnchorConcentration
import LogicUnity.CrossRepo.DotEClosureAnchorFork
import LogicUnity.CrossRepo.DotEClosureAnchorNative
import LogicUnity.CrossRepo.DotEClosureAnchorRestore
import LogicUnity.CrossRepo.DotEClosureAnchorSucc
import LogicUnity.CrossRepo.DotEClosureCapDescent
import LogicUnity.CrossRepo.DotEClosureCommonRootReflection
import LogicUnity.CrossRepo.DotEClosureCommonRootRows
import LogicUnity.CrossRepo.DotEClosureOriginBounds
import LogicUnity.CrossRepo.DotEClosureOriginTree
import LogicUnity.CrossRepo.DotEClosurePacketFrontier
import LogicUnity.CrossRepo.DotEClosurePacketGeometry
import LogicUnity.CrossRepo.DotEClosurePacketHorizon
import LogicUnity.CrossRepo.DotEClosurePacketLayer
import LogicUnity.CrossRepo.DotEClosurePacketNoJump
import LogicUnity.CrossRepo.DotEClosurePacketSeed
import LogicUnity.CrossRepo.DotEClosurePacketSweep
import LogicUnity.CrossRepo.DotEClosurePacketTerminal
import LogicUnity.CrossRepo.DotEClosurePinOriginLimit
import LogicUnity.CrossRepo.DotEClosurePositiveOriginHeight
import LogicUnity.CrossRepo.DotEClosureSubcapCover
import LogicUnity.CrossRepo.DotEClosureSubcapSweep
import LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
import LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotEClosureAnchorConcentration,
    `LogicUnity.CrossRepo.DotEClosureAnchorFork,
    `LogicUnity.CrossRepo.DotEClosureAnchorNative,
    `LogicUnity.CrossRepo.DotEClosureAnchorRestore,
    `LogicUnity.CrossRepo.DotEClosureAnchorSucc,
    `LogicUnity.CrossRepo.DotEClosureCapDescent,
    `LogicUnity.CrossRepo.DotEClosureCommonRootReflection,
    `LogicUnity.CrossRepo.DotEClosureCommonRootRows,
    `LogicUnity.CrossRepo.DotEClosureOriginBounds,
    `LogicUnity.CrossRepo.DotEClosureOriginTree,
    `LogicUnity.CrossRepo.DotEClosurePacketFrontier,
    `LogicUnity.CrossRepo.DotEClosurePacketGeometry,
    `LogicUnity.CrossRepo.DotEClosurePacketHorizon,
    `LogicUnity.CrossRepo.DotEClosurePacketLayer,
    `LogicUnity.CrossRepo.DotEClosurePacketNoJump,
    `LogicUnity.CrossRepo.DotEClosurePacketSeed,
    `LogicUnity.CrossRepo.DotEClosurePacketSweep,
    `LogicUnity.CrossRepo.DotEClosurePacketTerminal,
    `LogicUnity.CrossRepo.DotEClosurePinOriginLimit,
    `LogicUnity.CrossRepo.DotEClosurePositiveOriginHeight,
    `LogicUnity.CrossRepo.DotEClosureSubcapCover,
    `LogicUnity.CrossRepo.DotEClosureSubcapSweep,
    `LogicUnity.CrossRepo.GeminiCrossRootThirdJoint,
    `LogicUnity.CrossRepo.GeminiWitnessForwardSplitBound]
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
