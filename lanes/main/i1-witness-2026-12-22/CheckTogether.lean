import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.RealizeCompletionDelete
import LogicUnity.CrossRepo.RealizeCompletionProjection
import LogicUnity.CrossRepo.RealizeCompletionCoordinates
import LogicUnity.CrossRepo.RealizeCompletionFiber
import LogicUnity.CrossRepo.RealizeCompletionLoaded
import LogicUnity.CrossRepo.RealizeCompletionMinimal
import LogicUnity.CrossRepo.RealizeCompletionTest
import LogicUnity.CrossRepo.RealizeCompletionRepair
import LogicUnity.CrossRepo.RealizeCompletionReword
import LogicUnity.CrossRepo.RealizeCompletionSelection
import LogicUnity.CrossRepo.RealizeCompletionLabels
import LogicUnity.CrossRepo.RealizeCompletionRetention
import LogicUnity.CrossRepo.RealizeCompletionSuitable
import LogicUnity.CrossRepo.RealizeCompletionRestart
import LogicUnity.CrossRepo.RealizeCompletionSchedule
import LogicUnity.CrossRepo.RealizeCompletionConverse
import LogicUnity.CrossRepo.RealizeCompletionSingle
import LogicUnity.CrossRepo.RealizeCompletionPullback
import LogicUnity.CrossRepo.RealizeCompletionAgreement
import LogicUnity.CrossRepo.RealizeCompletionBackward
import LogicUnity.CrossRepo.RealizeCompletionPreselect
import LogicUnity.CrossRepo.RealizeCompletionHistory
import LogicUnity.CrossRepo.RealizeCompletionPath
import LogicUnity.CrossRepo.RealizeCompletionPlan
import LogicUnity.CrossRepo.RealizeCompletionNonrigid
import LogicUnity.CrossRepo.RealizeCompletionRaise
import LogicUnity.CrossRepo.RealizeCompletionMultiplicity
import LogicUnity.CrossRepo.RealizeCompletionMiddle
import LogicUnity.CrossRepo.RealizeCompletionIndependence
import LogicUnity.CrossRepo.RealizeCompletionPrepared
import LogicUnity.CrossRepo.RealizeCompletionUniversal
import LogicUnity.CrossRepo.RealizeCompletionFinite
import LogicUnity.CrossRepo.RealizeCompletionComparison
import LogicUnity.CrossRepo.RealizeCompletionSaturated
import LogicUnity.CrossRepo.RealizeCompletionProduct
import LogicUnity.CrossRepo.RealizeCompletionCharacterization
import LogicUnity.CrossRepo.RealizeCompletionTransport
import LogicUnity.CrossRepo.RealizeCompletionDescent
import LogicUnity.CrossRepo.RealizeCompletionCommon
import LogicUnity.CrossRepo.RealizeCompletionFailure
import LogicUnity.CrossRepo.RealizeCompletionVerdict
import LogicUnity.CrossRepo.RealizeCompletionCommonSetup
import LogicUnity.CrossRepo.RealizeCompletionCommonRequests
import LogicUnity.CrossRepo.RealizeCompletionCommonLevels
import LogicUnity.CrossRepo.RealizeCompletionCommonPair
import LogicUnity.CrossRepo.RealizeCompletionCommonTest
import LogicUnity.CrossRepo.RealizeCompletionCommonFront
import LogicUnity.CrossRepo.RealizeCompletionJointMinimum
import LogicUnity.CrossRepo.RealizeCompletionJointOrbit
import LogicUnity.CrossRepo.RealizeCompletionJointTest

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.RealizeTapeFront,
    `LogicUnity.CrossRepo.RealizeCompletionDelete,
    `LogicUnity.CrossRepo.RealizeCompletionProjection,
    `LogicUnity.CrossRepo.RealizeCompletionCoordinates,
    `LogicUnity.CrossRepo.RealizeCompletionFiber,
    `LogicUnity.CrossRepo.RealizeCompletionLoaded,
    `LogicUnity.CrossRepo.RealizeCompletionMinimal,
    `LogicUnity.CrossRepo.RealizeCompletionTest,
    `LogicUnity.CrossRepo.RealizeCompletionRepair,
    `LogicUnity.CrossRepo.RealizeCompletionReword,
    `LogicUnity.CrossRepo.RealizeCompletionSelection,
    `LogicUnity.CrossRepo.RealizeCompletionLabels,
    `LogicUnity.CrossRepo.RealizeCompletionRetention,
    `LogicUnity.CrossRepo.RealizeCompletionSuitable,
    `LogicUnity.CrossRepo.RealizeCompletionRestart,
    `LogicUnity.CrossRepo.RealizeCompletionSchedule,
    `LogicUnity.CrossRepo.RealizeCompletionConverse,
    `LogicUnity.CrossRepo.RealizeCompletionSingle,
    `LogicUnity.CrossRepo.RealizeCompletionPullback,
    `LogicUnity.CrossRepo.RealizeCompletionAgreement,
    `LogicUnity.CrossRepo.RealizeCompletionBackward,
    `LogicUnity.CrossRepo.RealizeCompletionPreselect,
    `LogicUnity.CrossRepo.RealizeCompletionHistory,
    `LogicUnity.CrossRepo.RealizeCompletionPath,
    `LogicUnity.CrossRepo.RealizeCompletionPlan,
    `LogicUnity.CrossRepo.RealizeCompletionNonrigid,
    `LogicUnity.CrossRepo.RealizeCompletionRaise,
    `LogicUnity.CrossRepo.RealizeCompletionMultiplicity,
    `LogicUnity.CrossRepo.RealizeCompletionMiddle,
    `LogicUnity.CrossRepo.RealizeCompletionIndependence,
    `LogicUnity.CrossRepo.RealizeCompletionPrepared,
    `LogicUnity.CrossRepo.RealizeCompletionUniversal,
    `LogicUnity.CrossRepo.RealizeCompletionFinite,
    `LogicUnity.CrossRepo.RealizeCompletionComparison,
    `LogicUnity.CrossRepo.RealizeCompletionSaturated,
    `LogicUnity.CrossRepo.RealizeCompletionProduct,
    `LogicUnity.CrossRepo.RealizeCompletionCharacterization,
    `LogicUnity.CrossRepo.RealizeCompletionTransport,
    `LogicUnity.CrossRepo.RealizeCompletionDescent,
    `LogicUnity.CrossRepo.RealizeCompletionCommon,
    `LogicUnity.CrossRepo.RealizeCompletionFailure,
    `LogicUnity.CrossRepo.RealizeCompletionVerdict,
    `LogicUnity.CrossRepo.RealizeCompletionCommonSetup,
    `LogicUnity.CrossRepo.RealizeCompletionCommonRequests,
    `LogicUnity.CrossRepo.RealizeCompletionCommonLevels,
    `LogicUnity.CrossRepo.RealizeCompletionCommonPair,
    `LogicUnity.CrossRepo.RealizeCompletionCommonTest,
    `LogicUnity.CrossRepo.RealizeCompletionCommonFront,
    `LogicUnity.CrossRepo.RealizeCompletionJointMinimum,
    `LogicUnity.CrossRepo.RealizeCompletionJointOrbit,
    `LogicUnity.CrossRepo.RealizeCompletionJointTest]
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
