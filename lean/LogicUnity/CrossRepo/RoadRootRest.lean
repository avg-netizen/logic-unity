import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.RoadClosureIHead
import LogicUnity.CrossRepo.RoadFiniteProofAudNota
import LogicUnity.CrossRepo.RoadFiniteProofCmpFacts
import LogicUnity.CrossRepo.RoadFiniteProofSec
import LogicUnity.CrossRepo.RoadFiniteProofUpChain
import LogicUnity.CrossRepo.RoadFiniteProofUpType
import LogicUnity.CrossRepo.RoadOneMeasureBelow
import LogicUnity.CrossRepo.RoadOneMeasureNormalShortRest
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
/-!
# Root file: the modules `Road*` outside the five tracks

Imports the 24 end modules of this group and proves nothing: whoever builds this file builds all 64 modules of the group, 5504 modules of the project in all.
Written by `lanes/main/agents-2026-12-23/clean-up-3/scratch/rest.py`; run it again when a module is added. An end module is one that no other module of the group imports.

**Left out:** `RoadFiniteProofOrder`, does not compile; `RoadClosureICofinal`, in work when this file was made.

**By other agents.** Some modules of the group from before 22 December may be by other agents; the authors are not recorded. Imported by name, as results of their own: `GeminiClosureEFirstLimit`, `GeminiClosureELimitWalls` (by Gemini, statements checked by us; no module of ours uses them). The others below come in through others. To come in means that a module is imported, not that a result rests on it, and building it is no reading of its statements.
* Gemini, by the name of the module, 11; modules by Gemini with other names are not counted here:
GeminiClosureEFirstLimit GeminiClosureELimitWalls GeminiClosureIPosCoreLastCut GeminiFiniteProofL1 GeminiFiniteProofL2 GeminiFiniteProofS2
GeminiFiniteProofWired GeminiRankWidthAllNarrowClosure GeminiRankWidthFiveCompression GeminiRankWidthThreshold GeminiRankWidthW
* Dot, 940, by the first word: DotWilken* 755, DotI* 48, DotRelative* 35, DotCone* 32, DotLink* 26, DotAnswer* 10, DotSecond* 9, DotCompiler* 9, DotBuchholz* 8, DotDouble* 5, DotBetween* 2, DotJoint* 1.
-/
