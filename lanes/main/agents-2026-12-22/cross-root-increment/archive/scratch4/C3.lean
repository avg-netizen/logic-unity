import LogicUnity.CrossRepo.RoadCrossRootIncOmega
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawIsolatedProduct BOPath BOPath.Above
def eight : List Pat := [
  [([3,4,5],1),([0,1,3,5,6],2)], [([3,4,5],1),([0,1,3,4,5,6],3)], [([3,4,5],1),([0,1,2,3,4,5,6],3)],
  [([0,1,2,4,5],2),([0,1,3,5,6],2)], [([0,1,2,4,5],2),([0,1,3,4,5,6],3)], [([0,1,2,4,5],2),([0,1,2,3,4,5,6],3)],
  [([0,1,3,4,5],2)], [([0,1,3,4,5],2),([0,1,2,5,6],2)]]
#eval eight.map fun R => (stableOK (base ++ [nodeRow 0 3] ++ R), unaryRank 60 (base ++ [nodeRow 0 3] ++ R), isolatedOK (nodeRow 0 3 :: R))
#eval stableOK (base ++ RawTransientClosure.copies 3 mrows 4)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
