import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.RoadClosureICofinal
import LogicUnity.CrossRepo.RoadFiniteProofAudNota
import LogicUnity.CrossRepo.RoadFiniteProofCmpFacts
import LogicUnity.CrossRepo.RoadFiniteProofSec
import LogicUnity.CrossRepo.RoadFiniteProofUpChain
import LogicUnity.CrossRepo.RoadFiniteProofUpType
import LogicUnity.CrossRepo.RoadOneMeasureBelow
import LogicUnity.CrossRepo.RoadOneMeasureNormalShortRest
import LogicUnity.CrossRepo.RoadPatMatAddCore
import LogicUnity.CrossRepo.RoadPatMatAddF4
import LogicUnity.CrossRepo.RoadPatMatCovVal
import LogicUnity.CrossRepo.RoadPatMatCovWqo
import LogicUnity.CrossRepo.RoadPatMatGap
import LogicUnity.CrossRepo.RoadPatMatHunWo
import LogicUnity.CrossRepo.RoadPatOrdTrans
import LogicUnity.CrossRepo.RoadRankCIterate
import LogicUnity.CrossRepo.RoadRankThreeLeftDouble
import LogicUnity.CrossRepo.RoadRecoverApplyFactors
import LogicUnity.CrossRepo.RoadRecoverOne
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadWilkenSvo
import LogicUnity.CrossRepo.RoadWitnessReduceValid
import LogicUnity.CrossRepo.RoadWitnessRigid
import LogicUnity.CrossRepo.RoadmapAudit3
import LogicUnity.CrossRepo.RoadmapCone
import LogicUnity.CrossRepo.RoadmapHeight
import LogicUnity.CrossRepo.RoadmapOffset
import LogicUnity.CrossRepo.RoadmapPins
import LogicUnity.CrossRepo.RoadmapStep
import LogicUnity.CrossRepo.RoadmapTriples
import LogicUnity.CrossRepo.GeminiClosureEFirstLimit
import LogicUnity.CrossRepo.GeminiClosureELimitWalls
import LogicUnity.CrossRepo.GeminiClosureEWallTower
import LogicUnity.CrossRepo.GeminiClosureILastCutHeads
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase
import LogicUnity.CrossRepo.GeminiWitnessForwardSplitBoundComplete
import LogicUnity.CrossRepo.GeminiClosureEOmegaPowOmega
import LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower
import LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable
import LogicUnity.CrossRepo.GeminiRankWideSideFiveRows
import LogicUnity.CrossRepo.GeminiRecoverMultiPoints
import LogicUnity.CrossRepo.GeminiWitnessForwardFiveD
import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteTargetLower
import LogicUnity.CrossRepo.DotRankWidthFiveReplayOver
import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlainFrame
import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamCopy
import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamRanked
import LogicUnity.CrossRepo.DotRankMovingHeaderDouble
import LogicUnity.CrossRepo.DotRankMovingHeaderNativePair
import LogicUnity.CrossRepo.DotRankMovingHeaderRouteReturn
import LogicUnity.CrossRepo.DotRankMovingHeaderAliasClass
import LogicUnity.CrossRepo.DotRankMovingHeaderLooseAliasClass
import LogicUnity.CrossRepo.DotRankMovingHeaderPairAlias
import LogicUnity.CrossRepo.DotRankMovingHeaderD2Reduction
import LogicUnity.CrossRepo.DotWitnessRaisedBandFork
import LogicUnity.CrossRepo.DotWitnessRaisedBandSourceClass
import LogicUnity.CrossRepo.TransfiniteVeblenFundSys
import LogicUnity.CrossRepo.Wilken2026FundSeq
import LogicUnity.CrossRepo.HardyVisibilitySVO
import LogicUnity.CrossRepo.JointPinsClosureOmegaSqCompression
/-!
# Root file: the modules `Road*` outside the five tracks

Imports the 31 end modules of this group and proves nothing: whoever builds this file builds all 88 modules of the group, 6660 modules of the project in all.
Written by `lanes/main/agents-2026-12-23/clean-up-3/scratch/rest.py`; run it again when a module is added. An end module is one that no other module of the group imports.

**Left out:** `RoadFiniteProofOrder`, does not compile.

**By other agents.** Some modules of the group from before 22 December may be by other agents; the authors are not recorded. Imported by name, as results of their own: `GeminiClosureEFirstLimit`, `GeminiClosureELimitWalls`, `GeminiClosureEWallTower`, `GeminiClosureILastCutHeads`, `GeminiRecoverTwoPoints`, `GeminiWitnessForwardFirstCase`, `GeminiWitnessForwardSplitBoundComplete`, `GeminiClosureEOmegaPowOmega`, `GeminiClosureEOmegaAddKTower`, `GeminiClosureIBrokenSuitable`, `GeminiRankWideSideFiveRows`, `GeminiRecoverMultiPoints`, `GeminiWitnessForwardFiveD` (by Gemini, statements checked by us; no module of ours uses them); `DotIClosurePositiveRepairFiniteTargetLower`, `DotRankWidthFiveReplayOver`, `DotRankWidthFiveReplayPlainFrame`, `DotRankWidthFiveReplaySeamCopy`, `DotRankWidthFiveReplaySeamRanked`, `DotRankMovingHeaderDouble`, `DotRankMovingHeaderNativePair`, `DotRankMovingHeaderRouteReturn`, `DotRankMovingHeaderAliasClass`, `DotRankMovingHeaderLooseAliasClass`, `DotRankMovingHeaderPairAlias`, `DotRankMovingHeaderD2Reduction`, `DotWitnessRaisedBandFork`, `DotWitnessRaisedBandSourceClass` (by Dot, statements checked by us, N:integrate-dot-1); `TransfiniteVeblenFundSys`, `Wilken2026FundSeq`, `HardyVisibilitySVO` (by Gemini, **provisional**: only the lists of theorems were compared, N:integrate-old; their heads say what is missing); `JointPinsClosureOmegaSqCompression` (author unknown, **provisional**: statements compared, N:check-e-wall-limit). The others below come in through others. To come in means that a module is imported, not that a result rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module, 31; modules by Gemini with other names are not counted here:
GeminiClosureEFirstLimit GeminiClosureELimitWalls GeminiClosureEOmegaAddKTower GeminiClosureEOmegaPowOmega GeminiClosureEWallTower
GeminiClosureIBrokenSuitable GeminiClosureILastCutHeads GeminiClosureIObstructions GeminiClosureIPosCoreLastCut GeminiFiniteProofL1
GeminiFiniteProofL2 GeminiFiniteProofS2 GeminiFiniteProofWired GeminiRankNoSuccCollapse GeminiRankWideSideFiveRows GeminiRankWidthAllNarrowClosure
GeminiRankWidthFiveCompression GeminiRankWidthThreshold GeminiRankWidthW GeminiRecoverAtlasBridge GeminiRecoverMultiPoints GeminiRecoverTwoPoints
GeminiRecoverUnrelatedMovers GeminiRecoverUnrelatedMovers2 GeminiWitnessForwardBand GeminiWitnessForwardContest GeminiWitnessForwardFirstCase
GeminiWitnessForwardFirstFork GeminiWitnessForwardFiveD GeminiWitnessForwardSplitBoundComplete GeminiWitnessForwardWindow
* Dot, 1137, by the first word: DotWilken* 755, DotI* 136, DotRank* 47, DotRecover* 38, DotRelative* 35, DotCone* 32, DotLink* 26, DotCross* 21, DotAnswer* 10, DotCompiler* 9, DotSecond* 9, DotBuchholz* 8, DotDouble* 5, DotWitness* 3, DotBetween* 2, DotJoint* 1.
-/
