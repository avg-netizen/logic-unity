import LogicUnity.CrossRepo.DotRecoverFullActual
import LogicUnity.CrossRepo.DotRecoverFullActualLowerAge
import LogicUnity.CrossRepo.DotRecoverFullActualLowerTransport
import LogicUnity.CrossRepo.DotRecoverFullActualOrbitBound
import LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff
import LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
import LogicUnity.CrossRepo.DotRecoverFullActualThreshold
import LogicUnity.CrossRepo.DotRecoverFullAgePalette
import LogicUnity.CrossRepo.DotRecoverFullAgreementAge
import LogicUnity.CrossRepo.DotRecoverFullAnchor
import LogicUnity.CrossRepo.DotRecoverFullAnchorTransport
import LogicUnity.CrossRepo.DotRecoverFullAnchorUniform
import LogicUnity.CrossRepo.DotRecoverFullAtlasSubstitution
import LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound
import LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation
import LogicUnity.CrossRepo.DotRecoverFullBlocks
import LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral
import LogicUnity.CrossRepo.DotRecoverFullBoundedAge
import LogicUnity.CrossRepo.DotRecoverFullBoundedPaths
import LogicUnity.CrossRepo.DotRecoverFullCappedAction
import LogicUnity.CrossRepo.DotRecoverFullClosureAge
import LogicUnity.CrossRepo.DotRecoverFullComparisonAge
import LogicUnity.CrossRepo.DotRecoverFullCompositionAge
import LogicUnity.CrossRepo.DotRecoverFullConstraintElimination
import LogicUnity.CrossRepo.DotRecoverFullCutBoundary
import LogicUnity.CrossRepo.DotRecoverFullDigits
import LogicUnity.CrossRepo.DotRecoverFullExactColumn
import LogicUnity.CrossRepo.DotRecoverFullExactInvariant
import LogicUnity.CrossRepo.DotRecoverFullFamily
import LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding
import LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar
import LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest
import LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore
import LogicUnity.CrossRepo.DotRecoverFullFresh
import LogicUnity.CrossRepo.DotRecoverFullFreshCountable
import LogicUnity.CrossRepo.DotRecoverFullGapMove
import LogicUnity.CrossRepo.DotRecoverFullGapQuotient
import LogicUnity.CrossRepo.DotRecoverFullGraphComparison
import LogicUnity.CrossRepo.DotRecoverFullGrid
import LogicUnity.CrossRepo.DotRecoverFullIdentityAge
import LogicUnity.CrossRepo.DotRecoverFullInterpolation
import LogicUnity.CrossRepo.DotRecoverFullLargeSeed
import LogicUnity.CrossRepo.DotRecoverFullLimitSeed
import LogicUnity.CrossRepo.DotRecoverFullLowerAction
import LogicUnity.CrossRepo.DotRecoverFullLowerAge
import LogicUnity.CrossRepo.DotRecoverFullMixedActual
import LogicUnity.CrossRepo.DotRecoverFullMixedResidue
import LogicUnity.CrossRepo.DotRecoverFullMixedTable
import LogicUnity.CrossRepo.DotRecoverFullMixedTail
import LogicUnity.CrossRepo.DotRecoverFullNamedBandObstruction
import LogicUnity.CrossRepo.DotRecoverFullOnePointReduction
import LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths
import LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter
import LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff
import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound
import LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant
import LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply
import LogicUnity.CrossRepo.DotRecoverFullOrbitRoots
import LogicUnity.CrossRepo.DotRecoverFullOrdinalCap
import LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing
import LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed
import LogicUnity.CrossRepo.DotRecoverFullOreActual
import LogicUnity.CrossRepo.DotRecoverFullOreAge
import LogicUnity.CrossRepo.DotRecoverFullOreClosure
import LogicUnity.CrossRepo.DotRecoverFullPowers
import LogicUnity.CrossRepo.DotRecoverFullPriority
import LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal
import LogicUnity.CrossRepo.DotRecoverFullPriorityLex
import LogicUnity.CrossRepo.DotRecoverFullPriorityList
import LogicUnity.CrossRepo.DotRecoverFullPriorityTail
import LogicUnity.CrossRepo.DotRecoverFullProfileCriterion
import LogicUnity.CrossRepo.DotRecoverFullRangeIntersection
import LogicUnity.CrossRepo.DotRecoverFullReducedPowers
import LogicUnity.CrossRepo.DotRecoverFullRefine
import LogicUnity.CrossRepo.DotRecoverFullResidualFamily
import LogicUnity.CrossRepo.DotRecoverFullRootColors
import LogicUnity.CrossRepo.DotRecoverFullScalarProgram
import LogicUnity.CrossRepo.DotRecoverFullSkeleton
import LogicUnity.CrossRepo.DotRecoverFullSkeletonPad
import LogicUnity.CrossRepo.DotRecoverFullSplitData
import LogicUnity.CrossRepo.DotRecoverFullStencil
import LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition
import LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed
import LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore
import LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid
import LogicUnity.CrossRepo.DotRecoverFullTransfer
import LogicUnity.CrossRepo.DotRecoverFullTwoType
import LogicUnity.CrossRepo.DotRecoverFullUnaryClosure
import LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction
import LogicUnity.CrossRepo.DotRecoverFullUniversalTerms
import LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer
import LogicUnity.CrossRepo.DotRecoverFullWeakPaths
import LogicUnity.CrossRepo.DotRecoverFullWindowTypes
import LogicUnity.CrossRepo.DotRecoverFullWithIdentity

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotRecoverFullActual,
    `LogicUnity.CrossRepo.DotRecoverFullActualLowerAge,
    `LogicUnity.CrossRepo.DotRecoverFullActualLowerTransport,
    `LogicUnity.CrossRepo.DotRecoverFullActualOrbitBound,
    `LogicUnity.CrossRepo.DotRecoverFullActualOrbitIff,
    `LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles,
    `LogicUnity.CrossRepo.DotRecoverFullActualThreshold,
    `LogicUnity.CrossRepo.DotRecoverFullAgePalette,
    `LogicUnity.CrossRepo.DotRecoverFullAgreementAge,
    `LogicUnity.CrossRepo.DotRecoverFullAnchor,
    `LogicUnity.CrossRepo.DotRecoverFullAnchorTransport,
    `LogicUnity.CrossRepo.DotRecoverFullAnchorUniform,
    `LogicUnity.CrossRepo.DotRecoverFullAtlasSubstitution,
    `LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound,
    `LogicUnity.CrossRepo.DotRecoverFullAtlasTruncation,
    `LogicUnity.CrossRepo.DotRecoverFullBlocks,
    `LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral,
    `LogicUnity.CrossRepo.DotRecoverFullBoundedAge,
    `LogicUnity.CrossRepo.DotRecoverFullBoundedPaths,
    `LogicUnity.CrossRepo.DotRecoverFullCappedAction,
    `LogicUnity.CrossRepo.DotRecoverFullClosureAge,
    `LogicUnity.CrossRepo.DotRecoverFullComparisonAge,
    `LogicUnity.CrossRepo.DotRecoverFullCompositionAge,
    `LogicUnity.CrossRepo.DotRecoverFullConstraintElimination,
    `LogicUnity.CrossRepo.DotRecoverFullCutBoundary,
    `LogicUnity.CrossRepo.DotRecoverFullDigits,
    `LogicUnity.CrossRepo.DotRecoverFullExactColumn,
    `LogicUnity.CrossRepo.DotRecoverFullExactInvariant,
    `LogicUnity.CrossRepo.DotRecoverFullFamily,
    `LogicUnity.CrossRepo.DotRecoverFullFamilyEncoding,
    `LogicUnity.CrossRepo.DotRecoverFullFiniteAgeScalar,
    `LogicUnity.CrossRepo.DotRecoverFullFiniteGraphTest,
    `LogicUnity.CrossRepo.DotRecoverFullFiniteRoundupCore,
    `LogicUnity.CrossRepo.DotRecoverFullFresh,
    `LogicUnity.CrossRepo.DotRecoverFullFreshCountable,
    `LogicUnity.CrossRepo.DotRecoverFullGapMove,
    `LogicUnity.CrossRepo.DotRecoverFullGapQuotient,
    `LogicUnity.CrossRepo.DotRecoverFullGraphComparison,
    `LogicUnity.CrossRepo.DotRecoverFullGrid,
    `LogicUnity.CrossRepo.DotRecoverFullIdentityAge,
    `LogicUnity.CrossRepo.DotRecoverFullInterpolation,
    `LogicUnity.CrossRepo.DotRecoverFullLargeSeed,
    `LogicUnity.CrossRepo.DotRecoverFullLimitSeed,
    `LogicUnity.CrossRepo.DotRecoverFullLowerAction,
    `LogicUnity.CrossRepo.DotRecoverFullLowerAge,
    `LogicUnity.CrossRepo.DotRecoverFullMixedActual,
    `LogicUnity.CrossRepo.DotRecoverFullMixedResidue,
    `LogicUnity.CrossRepo.DotRecoverFullMixedTable,
    `LogicUnity.CrossRepo.DotRecoverFullMixedTail,
    `LogicUnity.CrossRepo.DotRecoverFullNamedBandObstruction,
    `LogicUnity.CrossRepo.DotRecoverFullOnePointReduction,
    `LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitAdapter,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitAgeIff,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitFiniteBound,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitInvariant,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply,
    `LogicUnity.CrossRepo.DotRecoverFullOrbitRoots,
    `LogicUnity.CrossRepo.DotRecoverFullOrdinalCap,
    `LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing,
    `LogicUnity.CrossRepo.DotRecoverFullOrdinalSeed,
    `LogicUnity.CrossRepo.DotRecoverFullOreActual,
    `LogicUnity.CrossRepo.DotRecoverFullOreAge,
    `LogicUnity.CrossRepo.DotRecoverFullOreClosure,
    `LogicUnity.CrossRepo.DotRecoverFullPowers,
    `LogicUnity.CrossRepo.DotRecoverFullPriority,
    `LogicUnity.CrossRepo.DotRecoverFullPriorityGlobal,
    `LogicUnity.CrossRepo.DotRecoverFullPriorityLex,
    `LogicUnity.CrossRepo.DotRecoverFullPriorityList,
    `LogicUnity.CrossRepo.DotRecoverFullPriorityTail,
    `LogicUnity.CrossRepo.DotRecoverFullProfileCriterion,
    `LogicUnity.CrossRepo.DotRecoverFullRangeIntersection,
    `LogicUnity.CrossRepo.DotRecoverFullReducedPowers,
    `LogicUnity.CrossRepo.DotRecoverFullRefine,
    `LogicUnity.CrossRepo.DotRecoverFullResidualFamily,
    `LogicUnity.CrossRepo.DotRecoverFullRootColors,
    `LogicUnity.CrossRepo.DotRecoverFullScalarProgram,
    `LogicUnity.CrossRepo.DotRecoverFullSkeleton,
    `LogicUnity.CrossRepo.DotRecoverFullSkeletonPad,
    `LogicUnity.CrossRepo.DotRecoverFullSplitData,
    `LogicUnity.CrossRepo.DotRecoverFullStencil,
    `LogicUnity.CrossRepo.DotRecoverFullStrictSuperposition,
    `LogicUnity.CrossRepo.DotRecoverFullSuccessorSeed,
    `LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore,
    `LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid,
    `LogicUnity.CrossRepo.DotRecoverFullTransfer,
    `LogicUnity.CrossRepo.DotRecoverFullTwoType,
    `LogicUnity.CrossRepo.DotRecoverFullUnaryClosure,
    `LogicUnity.CrossRepo.DotRecoverFullUniversalTermAction,
    `LogicUnity.CrossRepo.DotRecoverFullUniversalTerms,
    `LogicUnity.CrossRepo.DotRecoverFullWeakComparisonTransfer,
    `LogicUnity.CrossRepo.DotRecoverFullWeakPaths,
    `LogicUnity.CrossRepo.DotRecoverFullWindowTypes,
    `LogicUnity.CrossRepo.DotRecoverFullWithIdentity]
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
