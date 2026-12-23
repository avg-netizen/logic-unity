import LogicUnity.CrossRepo.BOPathProjectionDichotomy
import LogicUnity.CrossRepo.ConeDownJointStackExact
import LogicUnity.CrossRepo.ConeWilkenUpperExact
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.PointerCoverTower
import LogicUnity.CrossRepo.PointerCoverPeak
import LogicUnity.CrossRepo.PointerCoverSharp
import LogicUnity.CrossRepo.PointerCoverParseCompare
import LogicUnity.CrossRepo.PointerCoverParseMinimum
import LogicUnity.CrossRepo.PointerCoverParseWqo
import LogicUnity.CrossRepo.PointerCoverTypeExact
import LogicUnity.CrossRepo.PointerCoverTypeSegment
import LogicUnity.CrossRepo.PointerCoverBetaCalculus
import LogicUnity.CrossRepo.PointerCoverExactCompare
import LogicUnity.CrossRepo.RoadRankADiagonal
import LogicUnity.CrossRepo.RoadRankAChain
import LogicUnity.CrossRepo.RoadRankBNarrow
import LogicUnity.CrossRepo.RoadRankBDecide
import LogicUnity.CrossRepo.RoadRankCForest
import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.CrossRepo.RoadRankCIterate
import LogicUnity.CrossRepo.DotRankNCTSix
import LogicUnity.CrossRepo.DotRankNCTEndpointSix
import LogicUnity.CrossRepo.DotRankNCTSound
import LogicUnity.CrossRepo.RankLinkedSupremum
import LogicUnity.CrossRepo.RankLinkedStable
import LogicUnity.CrossRepo.RankLinkedBounds
import LogicUnity.CrossRepo.RankWidthFive
import LogicUnity.CrossRepo.RankWidthSeed
import LogicUnity.CrossRepo.RankWidthArrowBound
import LogicUnity.CrossRepo.BOPathIntervalStage
import LogicUnity.CrossRepo.BOPathIntervalGap
import LogicUnity.CrossRepo.BOPathIntervalBounds
import LogicUnity.CrossRepo.BOPathIntervalBareBounds
import LogicUnity.CrossRepo.BOPathIntervalBareAssembly
import LogicUnity.CrossRepo.ImageCoreCrossingCore
import LogicUnity.CrossRepo.JointPinsFullDemandReduction
import LogicUnity.CrossRepo.JointPinsRankProducts
import LogicUnity.CrossRepo.JointPinsRankQi
import LogicUnity.CrossRepo.JointPinsRankMeasure
import LogicUnity.CrossRepo.JointPinsRankLaws
import LogicUnity.CrossRepo.JointPinsRankElementary
import LogicUnity.CrossRepo.JointPinsRankNative
import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.BOPathSuccessorOrder
import LogicUnity.CrossRepo.BOPathSuccessorComparison
import LogicUnity.CrossRepo.RoadmapCone
import LogicUnity.CrossRepo.RootTowerRoots
import LogicUnity.CrossRepo.RealizeQiUniversality
import LogicUnity.CrossRepo.RealizeQiProcess
import LogicUnity.CrossRepo.RealizeProductTransfer
import LogicUnity.CrossRepo.RealizeObserverIdem
import LogicUnity.CrossRepo.AlgebraBetweenSeedObstruction
import LogicUnity.CrossRepo.RealizePairExtension
import LogicUnity.CrossRepo.CoiterateSmallMeasures
import LogicUnity.CrossRepo.MitchellRankTransfinite
import LogicUnity.CrossRepo.MeasureDependentMitchell
import LogicUnity.CrossRepo.LineagesUnion
import LogicUnity.CrossRepo.LineagesRunIndex
import LogicUnity.CrossRepo.LineagesComparison
import LogicUnity.CrossRepo.LineagesClassification
import LogicUnity.CrossRepo.LineagesLastRow
import LogicUnity.CrossRepo.BOPathPrimitiveOrder
import LogicUnity.CrossRepo.BOPathPrimitiveCalculus
import LogicUnity.CrossRepo.BOPathReversal
import LogicUnity.CrossRepo.BOPathStrict
import LogicUnity.CrossRepo.DotWilkenQuinaryVertexAgreement
import LogicUnity.CrossRepo.DotWilkenListOrderLocation
import LogicUnity.CrossRepo.JointPinsWellorderComparison
import LogicUnity.CrossRepo.JointPinsWellorderIterateTransitive
import LogicUnity.CrossRepo.JointPinsWellorderDirectTest
import LogicUnity.CrossRepo.JointPinsWellorderPieceReflect
import LogicUnity.CrossRepo.JointPinsWellorderPieceFactors
import LogicUnity.CrossRepo.JointPinsWellorderPieceDivide
import LogicUnity.CrossRepo.JointPinsWellorderPieceDilator
import LogicUnity.CrossRepo.JointPinsWellorderPieceChain
import LogicUnity.CrossRepo.RoadMixedMinimaStem
import LogicUnity.CrossRepo.RoadMixedMinimaAnchor
import LogicUnity.CrossRepo.RoadMixedMinimaLeftover
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadFiniteProofUpChain
import LogicUnity.CrossRepo.RoadFiniteProofReduce
import LogicUnity.CrossRepo.RoadFiniteProofUpType
import LogicUnity.CrossRepo.RoadCrossRootPlainWitOld
open Lean Elab Command
def mods : List String := ["BOPathProjectionDichotomy","ConeDownJointStackExact","ConeWilkenUpperExact","HeightWilkenTraceHeight","HeightChainUpperExact","PointerCoverTower","PointerCoverPeak","PointerCoverSharp","PointerCoverParseCompare","PointerCoverParseMinimum","PointerCoverParseWqo","PointerCoverTypeExact","PointerCoverTypeSegment","PointerCoverBetaCalculus","PointerCoverExactCompare","RoadRankADiagonal","RoadRankAChain","RoadRankBNarrow","RoadRankBDecide","RoadRankCForest","RoadRankCSix","RoadRankCIterate","DotRankNCTSix","DotRankNCTEndpointSix","DotRankNCTSound","RankLinkedSupremum","RankLinkedStable","RankLinkedBounds","RankWidthFive","RankWidthSeed","RankWidthArrowBound","BOPathIntervalStage","BOPathIntervalGap","BOPathIntervalBounds","BOPathIntervalBareBounds","BOPathIntervalBareAssembly","ImageCoreCrossingCore","JointPinsFullDemandReduction","JointPinsRankProducts","JointPinsRankQi","JointPinsRankMeasure","JointPinsRankLaws","JointPinsRankElementary","JointPinsRankNative","RealizeTapeFront","RealizeTapePointwiseCounter","BOPathSuccessorOrder","BOPathSuccessorComparison","RoadmapCone","RootTowerRoots","RealizeQiUniversality","RealizeQiProcess","RealizeProductTransfer","RealizeObserverIdem","AlgebraBetweenSeedObstruction","RealizePairExtension","CoiterateSmallMeasures","MitchellRankTransfinite","MeasureDependentMitchell","LineagesUnion","LineagesRunIndex","LineagesComparison","LineagesClassification","LineagesLastRow","BOPathPrimitiveOrder","BOPathPrimitiveCalculus","BOPathReversal","BOPathStrict","DotWilkenQuinaryVertexAgreement","DotWilkenListOrderLocation","JointPinsWellorderComparison","JointPinsWellorderIterateTransitive","JointPinsWellorderDirectTest","JointPinsWellorderPieceReflect","JointPinsWellorderPieceFactors","JointPinsWellorderPieceDivide","JointPinsWellorderPieceDilator","JointPinsWellorderPieceChain","RoadMixedMinimaStem","RoadMixedMinimaAnchor","RoadMixedMinimaLeftover","RoadStem256","RoadFiniteProofUpChain","RoadFiniteProofReduce","RoadFiniteProofUpType","RoadCrossRootPlainWitOld"]
run_cmd do
  let env ← getEnv
  for m in mods do
    let some i := env.getModuleIdx? (.mkStr `LogicUnity.CrossRepo m) | logInfo m!"{m}: not loaded"
    let ns := env.header.moduleData[i.toNat]!.constNames
    let mut all : NameSet := {}
    let mut bad : Array Name := #[]
    let mut thms : Nat := 0
    for n in ns do
      if let some (.thmInfo _) := env.find? n then thms := thms+1
      let ax ← liftCoreM (collectAxioms n)
      for a in ax do
        all := all.insert a
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do bad := bad.push n
    logInfo m!"{m}: {ns.size} constants, {thms} theorems, axioms {all.toList}, others in {bad.toList}"
