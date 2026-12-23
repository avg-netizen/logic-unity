import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
def unst : List Pat := [
def h0 : Pat := base ++ [([0,2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)]
example : (completed h0).length = 7 := by decide +kernel
example : (completed h0).length = 6 := by decide +kernel
example : stableOK h0 = false := by decide +kernel
example : holds 6 3 h0 = false := by decide +kernel
example : stays 6 3 h0 = false := by decide +kernel
example : OmegaLinedSeeds.patternSyntax h0 = true := by decide +kernel
