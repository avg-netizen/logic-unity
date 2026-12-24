import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
import LogicUnity.CrossRepo.RoadCrossRootWqoFive
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
def short (P : LogicUnity.TrackA.Raw.Pat) : Bool := P.dropLast.all fun r => decide (r.1.length ≤ 4)
#check @runRk
#eval ((Count.tapes 2).filter fun P => !short P).map fun P => (P.drop 3, runRk 60 P)
