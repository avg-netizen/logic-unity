import LogicUnity.CrossRepo.RoadCrossRootPlainLeaves
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#eval (descT Calc.rootZero).isSome
#eval match descT Calc.rootZero with | some (.low f) => f.1 == 0 | _ => false
#eval ((describeS Calc.rootZero))
