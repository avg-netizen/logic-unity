import LogicUnity.CrossRepo.DotWitnessForwardFloorSmall
import LogicUnity.CrossRepo.DotWitnessForwardTableCert
import LogicUnity.CrossRepo.DotWitnessReverseAlignedWindow
import LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps
import LogicUnity.CrossRepo.DotWitnessReverseAtomicExact
import LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber
import LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw
import LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict
import LogicUnity.CrossRepo.DotWitnessReverseBandEdge
import LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge
import LogicUnity.CrossRepo.DotWitnessReverseBlock
import LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate
import LogicUnity.CrossRepo.DotWitnessReverseCarryDescent
import LogicUnity.CrossRepo.DotWitnessReverseCarryHidden
import LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins
import LogicUnity.CrossRepo.DotWitnessReverseCarryPins
import LogicUnity.CrossRepo.DotWitnessReverseCarryStep
import LogicUnity.CrossRepo.DotWitnessReverseCertificate
import LogicUnity.CrossRepo.DotWitnessReverseChartTranslation
import LogicUnity.CrossRepo.DotWitnessReverseDependencies
import LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest
import LogicUnity.CrossRepo.DotWitnessReverseForcedOrbit
import LogicUnity.CrossRepo.DotWitnessReverseGap
import LogicUnity.CrossRepo.DotWitnessReverseInheritedFloor
import LogicUnity.CrossRepo.DotWitnessReverseLeast
import LogicUnity.CrossRepo.DotWitnessReverseLockedExact
import LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel
import LogicUnity.CrossRepo.DotWitnessReverseMixedSquare
import LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail
import LogicUnity.CrossRepo.DotWitnessReverseNoHighFactor
import LogicUnity.CrossRepo.DotWitnessReverseOneRoof
import LogicUnity.CrossRepo.DotWitnessReverseOrbit
import LogicUnity.CrossRepo.DotWitnessReverseOrbitBands
import LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks
import LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal
import LogicUnity.CrossRepo.DotWitnessReverseOrbitShell
import LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine
import LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier
import LogicUnity.CrossRepo.DotWitnessReversePairResidue
import LogicUnity.CrossRepo.DotWitnessReversePartialCut
import LogicUnity.CrossRepo.DotWitnessReversePartialOnto
import LogicUnity.CrossRepo.DotWitnessReversePartialSnoc
import LogicUnity.CrossRepo.DotWitnessReversePinned
import LogicUnity.CrossRepo.DotWitnessReverseProfile
import LogicUnity.CrossRepo.DotWitnessReverseRoofCaps
import LogicUnity.CrossRepo.DotWitnessReverseRoofCompression
import LogicUnity.CrossRepo.DotWitnessReverseRoofDuel
import LogicUnity.CrossRepo.DotWitnessReverseRoofSpace
import LogicUnity.CrossRepo.DotWitnessReverseScalarVerdict
import LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback
import LogicUnity.CrossRepo.DotWitnessReverseShellCollapse
import LogicUnity.CrossRepo.DotWitnessReverseShiftMinima
import LogicUnity.CrossRepo.DotWitnessReverseShiftWindow
import LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier
import LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow
import LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress
import LogicUnity.CrossRepo.DotWitnessReverseTerminalDeficit
import LogicUnity.CrossRepo.DotWitnessReverseThinBarrier
import LogicUnity.CrossRepo.DotWitnessReverseTwoCaps
import LogicUnity.CrossRepo.DotWitnessReverseWideSeam
import LogicUnity.CrossRepo.DotWitnessReverseWindowExclusion
import LogicUnity.CrossRepo.DotWitnessReverseZeroCompression

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotWitnessForwardFloorSmall,
    `LogicUnity.CrossRepo.DotWitnessForwardTableCert,
    `LogicUnity.CrossRepo.DotWitnessReverseAlignedWindow,
    `LogicUnity.CrossRepo.DotWitnessReverseAnchoredGaps,
    `LogicUnity.CrossRepo.DotWitnessReverseAtomicExact,
    `LogicUnity.CrossRepo.DotWitnessReverseAtomicFiber,
    `LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw,
    `LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict,
    `LogicUnity.CrossRepo.DotWitnessReverseBandEdge,
    `LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge,
    `LogicUnity.CrossRepo.DotWitnessReverseBlock,
    `LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate,
    `LogicUnity.CrossRepo.DotWitnessReverseCarryDescent,
    `LogicUnity.CrossRepo.DotWitnessReverseCarryHidden,
    `LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins,
    `LogicUnity.CrossRepo.DotWitnessReverseCarryPins,
    `LogicUnity.CrossRepo.DotWitnessReverseCarryStep,
    `LogicUnity.CrossRepo.DotWitnessReverseCertificate,
    `LogicUnity.CrossRepo.DotWitnessReverseChartTranslation,
    `LogicUnity.CrossRepo.DotWitnessReverseDependencies,
    `LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest,
    `LogicUnity.CrossRepo.DotWitnessReverseForcedOrbit,
    `LogicUnity.CrossRepo.DotWitnessReverseGap,
    `LogicUnity.CrossRepo.DotWitnessReverseInheritedFloor,
    `LogicUnity.CrossRepo.DotWitnessReverseLeast,
    `LogicUnity.CrossRepo.DotWitnessReverseLockedExact,
    `LogicUnity.CrossRepo.DotWitnessReverseMiddleDuel,
    `LogicUnity.CrossRepo.DotWitnessReverseMixedSquare,
    `LogicUnity.CrossRepo.DotWitnessReverseMixedSquareFail,
    `LogicUnity.CrossRepo.DotWitnessReverseNoHighFactor,
    `LogicUnity.CrossRepo.DotWitnessReverseOneRoof,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbit,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbitBands,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbitBlocks,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbitOptimal,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbitShell,
    `LogicUnity.CrossRepo.DotWitnessReverseOrbitSpine,
    `LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier,
    `LogicUnity.CrossRepo.DotWitnessReversePairResidue,
    `LogicUnity.CrossRepo.DotWitnessReversePartialCut,
    `LogicUnity.CrossRepo.DotWitnessReversePartialOnto,
    `LogicUnity.CrossRepo.DotWitnessReversePartialSnoc,
    `LogicUnity.CrossRepo.DotWitnessReversePinned,
    `LogicUnity.CrossRepo.DotWitnessReverseProfile,
    `LogicUnity.CrossRepo.DotWitnessReverseRoofCaps,
    `LogicUnity.CrossRepo.DotWitnessReverseRoofCompression,
    `LogicUnity.CrossRepo.DotWitnessReverseRoofDuel,
    `LogicUnity.CrossRepo.DotWitnessReverseRoofSpace,
    `LogicUnity.CrossRepo.DotWitnessReverseScalarVerdict,
    `LogicUnity.CrossRepo.DotWitnessReverseScaleFeedback,
    `LogicUnity.CrossRepo.DotWitnessReverseShellCollapse,
    `LogicUnity.CrossRepo.DotWitnessReverseShiftMinima,
    `LogicUnity.CrossRepo.DotWitnessReverseShiftWindow,
    `LogicUnity.CrossRepo.DotWitnessReverseSlackBarrier,
    `LogicUnity.CrossRepo.DotWitnessReverseStretchedWindow,
    `LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress,
    `LogicUnity.CrossRepo.DotWitnessReverseTerminalDeficit,
    `LogicUnity.CrossRepo.DotWitnessReverseThinBarrier,
    `LogicUnity.CrossRepo.DotWitnessReverseTwoCaps,
    `LogicUnity.CrossRepo.DotWitnessReverseWideSeam,
    `LogicUnity.CrossRepo.DotWitnessReverseWindowExclusion,
    `LogicUnity.CrossRepo.DotWitnessReverseZeroCompression]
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
