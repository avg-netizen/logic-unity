import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
import LogicUnity.CrossRepo.RoadCrossRootTool
/-! Single questions of audit 12, with functions of the library. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
-- a tape of the recursive class with a last row (3,4,5,6,7)/2, so not flat (`Tool.in_iff`)
def nf : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2)]
#eval (OmegaLinedSeeds.patternSyntax nf, decide (nf = stem ++ nf.drop 3), (Tool.reader.run (nf.drop 3)).isSome)
-- the six tapes of `long4` with the proved `walk` (`walk_in`), compiled
#eval Count.long4.map (Count.walk base 7000)
#eval Count.long4.map (Count.walk base 6000)
-- the valid longer tapes over `out4` with five rows
#eval ((Count.tapes 3).filter Count.outFour).length
