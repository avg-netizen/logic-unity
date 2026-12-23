import LogicUnity.CrossRepo.RoadCrossRootOpsCount
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def t (P : Pat) : Bool := decide (P = stem ++ P.drop 3) && (Tool.reader.run (P.drop 3)).isSome
#eval (t (base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)]), t (base++[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3)]))
