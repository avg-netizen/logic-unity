import GenJoint
open LogicUnity.CrossRepo.RoadCrossRoot.Joint LogicUnity.CrossRepo.RoadCrossRoot.Calc
#eval (segOf deep).filter fun r => !decide (r.1.getD 0 9 = 0 ∨ r.1.length = 4)
