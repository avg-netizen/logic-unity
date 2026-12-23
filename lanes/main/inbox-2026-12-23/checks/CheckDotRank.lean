import LogicUnity.CrossRepo.DotRankNCTCofinal
import LogicUnity.CrossRepo.DotRankNCTEndpointChain
import LogicUnity.CrossRepo.DotRankNCTEndpointSix
import LogicUnity.CrossRepo.DotRankNCTIterate
import LogicUnity.CrossRepo.DotRankNCTLimit
import LogicUnity.CrossRepo.DotRankNCTSix
import LogicUnity.CrossRepo.DotRankNCTSound
import LogicUnity.CrossRepo.DotRankNCTSuccessor
import LogicUnity.CrossRepo.DotRankTransientMoveBlock
import LogicUnity.CrossRepo.DotRankTransientMoveCopy
import LogicUnity.CrossRepo.DotRankTransientMoveJump
import LogicUnity.CrossRepo.DotRankTransientMoveLiteral
import LogicUnity.CrossRepo.DotRankTransientMoveRows
import LogicUnity.CrossRepo.DotRankTransientMoveSound
import LogicUnity.CrossRepo.DotRankWidthCompressionAncestryMatrix
import LogicUnity.CrossRepo.DotRankWidthCompressionBalance
import LogicUnity.CrossRepo.DotRankWidthCompressionBank
import LogicUnity.CrossRepo.DotRankWidthCompressionBracket
import LogicUnity.CrossRepo.DotRankWidthCompressionCharts
import LogicUnity.CrossRepo.DotRankWidthCompressionColumns
import LogicUnity.CrossRepo.DotRankWidthCompressionContiguous
import LogicUnity.CrossRepo.DotRankWidthCompressionContinuation
import LogicUnity.CrossRepo.DotRankWidthCompressionContinuationCore
import LogicUnity.CrossRepo.DotRankWidthCompressionCriterion
import LogicUnity.CrossRepo.DotRankWidthCompressionExternal
import LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral
import LogicUnity.CrossRepo.DotRankWidthCompressionFamily
import LogicUnity.CrossRepo.DotRankWidthCompressionFrozen
import LogicUnity.CrossRepo.DotRankWidthCompressionGenerated
import LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked
import LogicUnity.CrossRepo.DotRankWidthCompressionInternal
import LogicUnity.CrossRepo.DotRankWidthCompressionLiteral
import LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound
import LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam
import LogicUnity.CrossRepo.DotRankWidthCompressionLiveTransport
import LogicUnity.CrossRepo.DotRankWidthCompressionNaturality
import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary
import LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim
import LogicUnity.CrossRepo.DotRankWidthCompressionPlacedBank
import LogicUnity.CrossRepo.DotRankWidthCompressionPrune
import LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound
import LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay
import LogicUnity.CrossRepo.DotRankWidthCompressionRegisters
import LogicUnity.CrossRepo.DotRankWidthUpperAncestry
import LogicUnity.CrossRepo.DotRankWidthUpperCatalogObstruction
import LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator
import LogicUnity.CrossRepo.DotRankWidthUpperDryOldNames
import LogicUnity.CrossRepo.DotRankWidthUpperDryReset
import LogicUnity.CrossRepo.DotRankWidthUpperDynamicLibrary
import LogicUnity.CrossRepo.DotRankWidthUpperErase
import LogicUnity.CrossRepo.DotRankWidthUpperFaultExample
import LogicUnity.CrossRepo.DotRankWidthUpperFaultSeam
import LogicUnity.CrossRepo.DotRankWidthUpperGrammarObstruction
import LogicUnity.CrossRepo.DotRankWidthUpperHigherLimits
import LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics
import LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative
import LogicUnity.CrossRepo.DotRankWidthUpperJointKernel
import LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure
import LogicUnity.CrossRepo.DotRankWidthUpperLive
import LogicUnity.CrossRepo.DotRankWidthUpperMarkerReset
import LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow
import LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra
import LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit
import LogicUnity.CrossRepo.DotRankWidthUpperMetaTower
import LogicUnity.CrossRepo.DotRankWidthUpperOldNames
import LogicUnity.CrossRepo.DotRankWidthUpperOmegaTower
import LogicUnity.CrossRepo.DotRankWidthUpperOperatorBound
import LogicUnity.CrossRepo.DotRankWidthUpperOperatorRename
import LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder
import LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction
import LogicUnity.CrossRepo.DotRankWidthUpperPassive
import LogicUnity.CrossRepo.DotRankWidthUpperRawOperator
import LogicUnity.CrossRepo.DotRankWidthUpperResetCheck
import LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure
import LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds
import LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare
import LogicUnity.CrossRepo.DotRankWidthUpperScriptSemantic
import LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex
import LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact
import LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset
import LogicUnity.CrossRepo.DotRankWidthUpperSpike
import LogicUnity.CrossRepo.DotRankWidthUpperSupSeparation
import LogicUnity.CrossRepo.DotRankWidthUpperUnboundedLevels

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.DotRankNCTCofinal,
    `LogicUnity.CrossRepo.DotRankNCTEndpointChain,
    `LogicUnity.CrossRepo.DotRankNCTEndpointSix,
    `LogicUnity.CrossRepo.DotRankNCTIterate,
    `LogicUnity.CrossRepo.DotRankNCTLimit,
    `LogicUnity.CrossRepo.DotRankNCTSix,
    `LogicUnity.CrossRepo.DotRankNCTSound,
    `LogicUnity.CrossRepo.DotRankNCTSuccessor,
    `LogicUnity.CrossRepo.DotRankTransientMoveBlock,
    `LogicUnity.CrossRepo.DotRankTransientMoveCopy,
    `LogicUnity.CrossRepo.DotRankTransientMoveJump,
    `LogicUnity.CrossRepo.DotRankTransientMoveLiteral,
    `LogicUnity.CrossRepo.DotRankTransientMoveRows,
    `LogicUnity.CrossRepo.DotRankTransientMoveSound,
    `LogicUnity.CrossRepo.DotRankWidthCompressionAncestryMatrix,
    `LogicUnity.CrossRepo.DotRankWidthCompressionBalance,
    `LogicUnity.CrossRepo.DotRankWidthCompressionBank,
    `LogicUnity.CrossRepo.DotRankWidthCompressionBracket,
    `LogicUnity.CrossRepo.DotRankWidthCompressionCharts,
    `LogicUnity.CrossRepo.DotRankWidthCompressionColumns,
    `LogicUnity.CrossRepo.DotRankWidthCompressionContiguous,
    `LogicUnity.CrossRepo.DotRankWidthCompressionContinuation,
    `LogicUnity.CrossRepo.DotRankWidthCompressionContinuationCore,
    `LogicUnity.CrossRepo.DotRankWidthCompressionCriterion,
    `LogicUnity.CrossRepo.DotRankWidthCompressionExternal,
    `LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral,
    `LogicUnity.CrossRepo.DotRankWidthCompressionFamily,
    `LogicUnity.CrossRepo.DotRankWidthCompressionFrozen,
    `LogicUnity.CrossRepo.DotRankWidthCompressionGenerated,
    `LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked,
    `LogicUnity.CrossRepo.DotRankWidthCompressionInternal,
    `LogicUnity.CrossRepo.DotRankWidthCompressionLiteral,
    `LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound,
    `LogicUnity.CrossRepo.DotRankWidthCompressionLiveSeam,
    `LogicUnity.CrossRepo.DotRankWidthCompressionLiveTransport,
    `LogicUnity.CrossRepo.DotRankWidthCompressionNaturality,
    `LogicUnity.CrossRepo.DotRankWidthCompressionNecessary,
    `LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim,
    `LogicUnity.CrossRepo.DotRankWidthCompressionPlacedBank,
    `LogicUnity.CrossRepo.DotRankWidthCompressionPrune,
    `LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound,
    `LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay,
    `LogicUnity.CrossRepo.DotRankWidthCompressionRegisters,
    `LogicUnity.CrossRepo.DotRankWidthUpperAncestry,
    `LogicUnity.CrossRepo.DotRankWidthUpperCatalogObstruction,
    `LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator,
    `LogicUnity.CrossRepo.DotRankWidthUpperDryOldNames,
    `LogicUnity.CrossRepo.DotRankWidthUpperDryReset,
    `LogicUnity.CrossRepo.DotRankWidthUpperDynamicLibrary,
    `LogicUnity.CrossRepo.DotRankWidthUpperErase,
    `LogicUnity.CrossRepo.DotRankWidthUpperFaultExample,
    `LogicUnity.CrossRepo.DotRankWidthUpperFaultSeam,
    `LogicUnity.CrossRepo.DotRankWidthUpperGrammarObstruction,
    `LogicUnity.CrossRepo.DotRankWidthUpperHigherLimits,
    `LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics,
    `LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative,
    `LogicUnity.CrossRepo.DotRankWidthUpperJointKernel,
    `LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure,
    `LogicUnity.CrossRepo.DotRankWidthUpperLive,
    `LogicUnity.CrossRepo.DotRankWidthUpperMarkerReset,
    `LogicUnity.CrossRepo.DotRankWidthUpperMaxShadow,
    `LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra,
    `LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit,
    `LogicUnity.CrossRepo.DotRankWidthUpperMetaTower,
    `LogicUnity.CrossRepo.DotRankWidthUpperOldNames,
    `LogicUnity.CrossRepo.DotRankWidthUpperOmegaTower,
    `LogicUnity.CrossRepo.DotRankWidthUpperOperatorBound,
    `LogicUnity.CrossRepo.DotRankWidthUpperOperatorRename,
    `LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder,
    `LogicUnity.CrossRepo.DotRankWidthUpperParentObstruction,
    `LogicUnity.CrossRepo.DotRankWidthUpperPassive,
    `LogicUnity.CrossRepo.DotRankWidthUpperRawOperator,
    `LogicUnity.CrossRepo.DotRankWidthUpperResetCheck,
    `LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure,
    `LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds,
    `LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare,
    `LogicUnity.CrossRepo.DotRankWidthUpperScriptSemantic,
    `LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex,
    `LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact,
    `LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset,
    `LogicUnity.CrossRepo.DotRankWidthUpperSpike,
    `LogicUnity.CrossRepo.DotRankWidthUpperSupSeparation,
    `LogicUnity.CrossRepo.DotRankWidthUpperUnboundedLevels]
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
