import LogicUnity.CrossRepo.GeminiCrossRootRestDecide3
import LogicUnity.CrossRepo.RoadCrossRootLeafRest
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.GeminiCrossRootRestDecide3
#eval @decide _ (decRestK [])
#eval @decide _ (decRestK [([0,1,2],1),([0,1,2,3],1)])
