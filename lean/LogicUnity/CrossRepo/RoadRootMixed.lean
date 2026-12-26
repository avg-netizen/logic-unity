import LogicUnity.CrossRepo.RoadMixedDsePts
import LogicUnity.CrossRepo.RoadMixedFastTape
import LogicUnity.CrossRepo.RoadMixedItc
import LogicUnity.CrossRepo.RoadMixedPage
import LogicUnity.CrossRepo.RoadMixedRecogCan
import LogicUnity.CrossRepo.RoadMixedSeedCriterion
import LogicUnity.CrossRepo.RoadMixedSetBeg
import LogicUnity.CrossRepo.GeminiMixedDescentThreshold
import LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima
import LogicUnity.CrossRepo.GeminiMixedReturns256Lt16
import LogicUnity.CrossRepo.GeminiMixedReturns65536
import LogicUnity.CrossRepo.GeminiMixedReturnsBarrier
import LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen
import LogicUnity.CrossRepo.GeminiMixedReturnsFourFar
import LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower
import LogicUnity.CrossRepo.GeminiMixedReturnsFullBandFar
import LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower
import LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier
import LogicUnity.CrossRepo.GeminiMixedTripleCompose
import LogicUnity.CrossRepo.GeminiMixedTripleNonMono
import LogicUnity.CrossRepo.GeminiSeedJ11J13Order
/-!
# Root file: Mixed (`lanes/main/mixed/EXPOSITION.md`)

Imports the 7 end modules of the track and proves nothing: whoever builds this file builds all 55 modules of the track, 4071 modules of the project in all (40 of WeakBase, 56 of OneMeasure, 483 of CrossRoot among them).
Written by `lanes/main/agents-2026-12-23/check-gemini-3/scratch/roots.py`; run it again when a module is added. An end module is one that no other module of the track imports.

**By other agents.** Imported by name, as results of their own: `GeminiMixedDescentThreshold`, `GeminiMixedPairWordFourMinima`, `GeminiMixedReturns256Lt16`, `GeminiMixedReturns65536`, `GeminiMixedReturnsBarrier`, `GeminiMixedReturnsFiveToFifteen`, `GeminiMixedReturnsFourFar`, `GeminiMixedReturnsFourLtTower`, `GeminiMixedReturnsFullBandFar`, `GeminiMixedReturnsThreeLtTower`, `GeminiMixedReturnsTwoBarrier`, `GeminiMixedTripleCompose`, `GeminiMixedTripleNonMono`, `GeminiSeedJ11J13Order` (by Gemini, statements checked by us; no module of ours uses them). All others by Gemini or Dot come in through modules of ours. To come in means that a module is imported, not that a result of the track rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module: `GeminiFiniteProofL1`, `GeminiFiniteProofL2`, `GeminiFiniteProofS2`, `GeminiFiniteProofWired`, `GeminiMixedDescentThreshold`, `GeminiMixedMinimaResidual2`, `GeminiMixedPairWordFourMinima`, `GeminiMixedReturns256Lt16`, `GeminiMixedReturns65536`, `GeminiMixedReturnsBarrier`, `GeminiMixedReturnsFiveToFifteen`, `GeminiMixedReturnsFourFar`, `GeminiMixedReturnsFourLtTower`, `GeminiMixedReturnsFullBandFar`, `GeminiMixedReturnsThreeLtTower`, `GeminiMixedReturnsTwoBarrier`, `GeminiMixedSeedPlaces`, `GeminiMixedSeedUpperJ13J14`, `GeminiMixedTripleCompose`, `GeminiMixedTripleNonMono`, `GeminiSeedJ11J13Order`, `GeminiSeedTransport`, `GeminiWitnessForwardBand`, `GeminiWitnessForwardContest`, `GeminiWitnessForwardFirstCase`, `GeminiWitnessForwardFirstFork`.
* Gemini, by the author line of a note (`tracks/A-reflection-algebra/notes`), 97; a lower bound:
AlgebraGappedShift AnswerCoreFirstChainThreshold AppFiniteCriticalAction AppFiniteLimitTransport AppFiniteMTransport AppFiniteSourceSupply
AppMovingJumpValuation AppSingleLevelPathBudget AppSingleLevelQiEvaluator CarlsonRankedBetaCalculus ConeBuchholzLevels ConeBuchholzLower
ConeBuchholzNCardinal ConePsiTranslation ConeUpBuchholzBound DoubleTreeQiDerivedWQO DoubleTreeQiDiagrams EffectiveSelfIndexedEpsilon
EffectiveSelfIndexedEpsilonOrder Gain2Omega2Upper Gain2SvoCollapse Gain2SvoExact Gain2VeblenCollapse HeightChainReachUpsilon
HeightCoreThetaDichotomy HeightRelStopsChainCut HeightRelStopsEpsPreimageRigidity HeightRelStopsTransfiniteOrbit HeightRichChainUpper
HeightRichTowerBands HeightStopsBeyondCycle HeightStopsFanTowerBHOBridge HeightStopsTerminalCaps HeightStopsTransfiniteOrbit HeightStopsUniformLower
HeightThetaGammaZero HeightThetaSvo HeightThetaTwoLevel HeightTowerLocChains HeightUniformLevels HeightWitnessSplit ImageCoreNoCrossingShift
ImageCoreOmegaPowOmegaAddOmega JointPinsCleanRankCalibration JointPinsCoreHardWalls JointPinsCoreLocation JointPinsPointwiseLeast JointPinsStageOne
JointPinsZfcEps0Calibration LaverDoughertyJech MeasureDependentMitchell PointerCoverBetaCalculus PointerCoverExactCompare RawZeroPrefixRecovery
RelativeKappaWallRecurrence RnAllRowCore313 RnBeyondCoreOmegaMulTwo RnCarlson2016BasicLemmas RnCarlson2016BasicLemmasDeferred RnCarlson2016Part1Sec2
RnCarlsonIncompressible RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonWilkenTracking RnCategoricity RnChainSharpHigherTransfer
RnCoreBoundEpsilonClosure RnDilatorIteratedCollapse RnEncoderRawBLP RnGeneralCoreHierarchy RnGeneralKappaRecursion RnIndexOmegaOmega
RnKappaRecursion RnKunenCoiterationFodor RnLimitAtoms RnNodeFaithfulBNestWQO RnNodeFaithfulNestBoundary RnNodeFaithfulUnitFree RnPatternWQODichotomy
RnQ2DirectUpper RnRespectingForestWQO RnRowKComponents RnSharpGammaZero RnSharpWilkenLandmarks RnSigmaBackAndForth RnSigmaExactUnconditional
RnSigmaOmegaBound RnSigmaRefutation RnSmallVeblenOrdinal RnWilken2018Independence SubtlePlainGamma0 TriplesMeasureSeeds UnitNotationCompilerPowOmega
WilkenBridgeFullBelowBHO WilkenBridgeRelativeFirstBand WilkenBridgeRelativeGammaZero WilkenBridgeRelativeSvoAndLvo
* Dot, 404, by the first word: DotWilken* 246, DotRelative* 35, DotCone* 32, DotLink* 26, DotCross* 21, DotAnswer* 10, DotCompiler* 9, DotSecond* 9, DotBuchholz* 8, DotDouble* 5, DotBetween* 2, DotJoint* 1.
Full lists: `through.txt` beside the program.
-/
