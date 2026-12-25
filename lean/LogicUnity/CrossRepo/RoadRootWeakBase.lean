import LogicUnity.CrossRepo.RoadWeakBaseBatStd
import LogicUnity.CrossRepo.RoadWeakBaseClnNat
import LogicUnity.CrossRepo.RoadWeakBaseCovUpEndSep
import LogicUnity.CrossRepo.RoadWeakBaseCvbSen
import LogicUnity.CrossRepo.RoadWeakBaseExactInd
import LogicUnity.CrossRepo.RoadWeakBaseExprCodType
import LogicUnity.CrossRepo.RoadWeakBaseFinLinStd
import LogicUnity.CrossRepo.RoadWeakBaseFinTapMain
import LogicUnity.CrossRepo.RoadWeakBaseFnlStd
import LogicUnity.CrossRepo.RoadWeakBaseGtzCtl
import LogicUnity.CrossRepo.RoadWeakBaseGtzHilStd
import LogicUnity.CrossRepo.RoadWeakBaseKrsMain
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdAEnd
import LogicUnity.CrossRepo.RoadWeakBaseKtOrdBEnd
import LogicUnity.CrossRepo.RoadWeakBaseMTypePhi
import LogicUnity.CrossRepo.RoadWeakBaseMifStd
import LogicUnity.CrossRepo.RoadWeakBaseNtySen
import LogicUnity.CrossRepo.RoadWeakBaseOnlSen
import LogicUnity.CrossRepo.RoadWeakBaseOnlStd
import LogicUnity.CrossRepo.RoadWeakBaseOrdACov
import LogicUnity.CrossRepo.RoadWeakBasePatEq
import LogicUnity.CrossRepo.RoadWeakBasePatNat
import LogicUnity.CrossRepo.RoadWeakBaseRetDep
import LogicUnity.CrossRepo.RoadWeakBaseSepFGEnd
import LogicUnity.CrossRepo.RoadWeakBaseSepGOrd
import LogicUnity.CrossRepo.RoadWeakBaseSepGSep
import LogicUnity.CrossRepo.RoadWeakBaseSepHSep
import LogicUnity.CrossRepo.RoadWeakBaseSepMSep
import LogicUnity.CrossRepo.RoadWeakBaseSocKrs
import LogicUnity.CrossRepo.RoadWeakBaseSynPar
import LogicUnity.CrossRepo.RoadWeakBaseTibCAca
import LogicUnity.CrossRepo.RoadWeakBaseTibCGod
import LogicUnity.CrossRepo.RoadWeakBaseTibMain
import LogicUnity.CrossRepo.RoadWeakBaseTibSAll
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetUCon
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiEach
import LogicUnity.CrossRepo.RoadWeakBaseUnpTiEmb
import LogicUnity.CrossRepo.RoadWeakBaseUnprovPaCon
import LogicUnity.CrossRepo.GeminiWeakBaseAnyStepCover
/-!
# Root file: RCA₀ (`lanes/main/weak-base/EXPOSITION.md`)

Imports the 38 end modules of the track and proves nothing: whoever builds this file builds all 614 modules of the track, 4301 modules of the project in all (6 of Mixed, 101 of OneMeasure, 608 of CrossRoot among them).
Written by `lanes/main/agents-2026-12-23/check-gemini-3/scratch/roots.py`; run it again when a module is added. An end module is one that no other module of the track imports.

**By other agents.** Imported by name, as results of their own: `GeminiWeakBaseAnyStepCover` (by Gemini, statements checked by us; no module of ours uses them). All others by Gemini or Dot come in through modules of ours. To come in means that a module is imported, not that a result of the track rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module: `GeminiCrossRootEpsBlocks`, `GeminiCrossRootNamesBridge`, `GeminiCrossRootRowOrder`, `GeminiCrossRootRowOrderMonotone`, `GeminiFiniteProofL1`, `GeminiFiniteProofL2`, `GeminiFiniteProofS2`, `GeminiFiniteProofWired`, `GeminiWeakBaseAnyStepCover`.
* Gemini, by the author line of a note (`tracks/A-reflection-algebra/notes`), 95; a lower bound:
AlgebraGappedShift AnswerCoreFirstChainThreshold AppFiniteCriticalAction AppFiniteLimitTransport AppFiniteMTransport AppFiniteSourceSupply
AppSingleLevelPathBudget AppSingleLevelQiEvaluator CarlsonRankedBetaCalculus ConeBuchholzLevels ConeBuchholzLower ConeBuchholzNCardinal
ConePsiTranslation ConeUpBuchholzBound DoubleTreeQiDerivedWQO DoubleTreeQiDiagrams EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder
Gain2Omega2Upper Gain2SvoCollapse Gain2SvoExact Gain2VeblenCollapse HeightChainReachUpsilon HeightCoreThetaDichotomy HeightRelStopsChainCut
HeightRelStopsEpsPreimageRigidity HeightRelStopsTransfiniteOrbit HeightRichChainUpper HeightRichTowerBands HeightStopsBeyondCycle
HeightStopsFanTowerBHOBridge HeightStopsTerminalCaps HeightStopsTransfiniteOrbit HeightStopsUniformLower HeightThetaGammaZero HeightThetaSvo
HeightThetaTwoLevel HeightTowerLocChains HeightUniformLevels HeightWitnessSplit ImageCoreNoCrossingShift ImageCoreOmegaPowOmegaAddOmega
JointPinsCleanRankCalibration JointPinsCoreHardWalls JointPinsCoreLocation JointPinsPointwiseLeast JointPinsStageOne JointPinsZfcEps0Calibration
LaverDoughertyJech MeasureDependentMitchell PointerCoverExactCompare RawZeroPrefixRecovery RelativeKappaWallRecurrence RnAllRowCore313
RnBeyondCoreOmegaMulTwo RnCarlson2016BasicLemmas RnCarlson2016BasicLemmasDeferred RnCarlson2016Part1Sec2 RnCarlsonIncompressible RnCarlsonRecurrence
RnCarlsonRow2Recurrence RnCarlsonWilkenTracking RnCategoricity RnChainSharpHigherTransfer RnCoreBoundEpsilonClosure RnDilatorIteratedCollapse
RnEncoderRawBLP RnGeneralCoreHierarchy RnGeneralKappaRecursion RnIndexOmegaOmega RnKappaRecursion RnKunenCoiterationFodor RnLimitAtoms
RnNodeFaithfulBNestWQO RnNodeFaithfulNestBoundary RnNodeFaithfulUnitFree RnPatternWQODichotomy RnQ2DirectUpper RnRespectingForestWQO
RnRowKComponents RnSharpGammaZero RnSharpWilkenLandmarks RnSigmaBackAndForth RnSigmaExactUnconditional RnSigmaOmegaBound RnSigmaRefutation
RnSmallVeblenOrdinal RnWilken2018Independence SubtlePlainGamma0 TriplesMeasureSeeds UnitNotationCompilerPowOmega WilkenBridgeFullBelowBHO
WilkenBridgeRelativeFirstBand WilkenBridgeRelativeGammaZero WilkenBridgeRelativeSvoAndLvo
* Dot, 405, by the first word: DotWilken* 246, DotRelative* 35, DotCone* 32, DotLink* 26, DotCross* 22, DotAnswer* 10, DotCompiler* 9, DotSecond* 9, DotBuchholz* 8, DotDouble* 5, DotBetween* 2, DotJoint* 1.
Full lists: `through.txt` beside the program.
-/
