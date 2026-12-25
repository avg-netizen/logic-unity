import LogicUnity.CrossRepo.RoadCrossRootMainTrackPairStay
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorFamily
import LogicUnity.CrossRepo.RoadCrossRootMainTrackTorLocate
import LogicUnity.CrossRepo.GeminiTrackAInvObstructions
import LogicUnity.CrossRepo.GeminiTrackAInvSeparation
import LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion
/-!
# Root file: Track A (`lanes/main/track-a/EXPOSITION.md`)

Imports the 3 end modules of the track and proves nothing: whoever builds this file builds all 36 modules of the track, 3841 modules of the project in all (4 of Mixed among them).
Written by `lanes/main/agents-2026-12-23/check-gemini-3/scratch/roots.py`; run it again when a module is added. An end module is one that no other module of the track imports.

**By other agents.** Imported by name, as results of their own: `GeminiTrackAInvObstructions`, `GeminiTrackAInvSeparation`, `GeminiTrackAInvBandExclusion` (by Gemini, statements checked by us; no module of ours uses them). All others by Gemini or Dot come in through modules of ours. To come in means that a module is imported, not that a result of the track rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module: `GeminiTrackAExactTransfer`, `GeminiTrackAInvAndI2`, `GeminiTrackAInvBandExclusion`, `GeminiTrackAInvObstructions`, `GeminiTrackAInvSeparation`, `GeminiTrackALimitExact2`.
* Gemini, by the author line of a note (`tracks/A-reflection-algebra/notes`), 95; a lower bound:
AlgebraGappedShift AnswerCoreFirstChainThreshold AppFiniteCriticalAction AppFiniteLimitTransport AppFiniteMTransport AppFiniteSourceSupply
AppMovingJumpValuation AppSingleLevelPathBudget AppSingleLevelQiEvaluator CarlsonRankedBetaCalculus CoiterateSmallMeasures ConeBuchholzLevels
ConeBuchholzLower ConeBuchholzNCardinal ConePsiTranslation ConeUpBuchholzBound DoubleTreeQiDerivedWQO DoubleTreeQiDiagrams
EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder Gain2Omega2Upper Gain2SvoCollapse Gain2SvoExact Gain2VeblenCollapse
HeightChainReachUpsilon HeightCoreThetaDichotomy HeightRelStopsChainCut HeightRelStopsEpsPreimageRigidity HeightRelStopsTransfiniteOrbit
HeightRichChainUpper HeightRichTowerBands HeightStopsBeyondCycle HeightStopsFanTowerBHOBridge HeightStopsTerminalCaps HeightStopsTransfiniteOrbit
HeightStopsUniformLower HeightThetaGammaZero HeightThetaSvo HeightThetaTwoLevel HeightTowerLocChains HeightUniformLevels HeightWitnessSplit
JointPinsCleanRankCalibration JointPinsCoreHardWalls JointPinsCoreLocation JointPinsPointwiseLeast JointPinsStageOne JointPinsZfcEps0Calibration
LaverDoughertyJech MeasureDependentMitchell PointerCoverExactCompare RawZeroPrefixRecovery RelativeKappaWallRecurrence RnAllRowCore313
RnBeyondCoreOmegaMulTwo RnCarlson2016BasicLemmas RnCarlson2016BasicLemmasDeferred RnCarlson2016Part1Sec2 RnCarlsonIncompressible RnCarlsonRecurrence
RnCarlsonRow2Recurrence RnCarlsonWilkenTracking RnCategoricity RnChainSharpHigherTransfer RnCoreBoundEpsilonClosure RnDilatorIteratedCollapse
RnEncoderRawBLP RnGeneralCoreHierarchy RnGeneralKappaRecursion RnIndexOmegaOmega RnKappaRecursion RnKunenCoiterationFodor RnLimitAtoms
RnNodeFaithfulBNestWQO RnNodeFaithfulNestBoundary RnNodeFaithfulUnitFree RnPatternWQODichotomy RnQ2DirectUpper RnRespectingForestWQO
RnRowKComponents RnSharpGammaZero RnSharpWilkenLandmarks RnSigmaBackAndForth RnSigmaExactUnconditional RnSigmaOmegaBound RnSigmaRefutation
RnSmallVeblenOrdinal RnWilken2018Independence SubtlePlainGamma0 TriplesMeasureSeeds UnitNotationCompilerPowOmega WilkenBridgeFullBelowBHO
WilkenBridgeRelativeFirstBand WilkenBridgeRelativeGammaZero WilkenBridgeRelativeSvoAndLvo
* Dot, 383, by the first word: DotWilken* 246, DotRelative* 35, DotCone* 32, DotLink* 26, DotAnswer* 10, DotCompiler* 9, DotSecond* 9, DotBuchholz* 8, DotDouble* 5, DotBetween* 2, DotJoint* 1.
Full lists: `through.txt` beside the program.
-/
