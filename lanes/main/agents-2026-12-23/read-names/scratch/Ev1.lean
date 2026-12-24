import LogicUnity.CrossRepo.RoadCrossRootMainComp
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open BOPath.Above.Product
def two : Pat := [([0,1,2],1),([0,1,2,3],1)]
#eval (family epsStep 0)
#eval ((List.range 3).map fun n => (family epsStep n).length)
#eval stem
#eval nameCl tabS 0 two
#eval nameCl tabS 1 two
#eval nameCl tabS 2 two
#eval nameCl tabS 1 stem
#eval nameCl tabS 2 stem
