import LogicUnity.CrossRepo.RoadCrossRootEpsTabNames
import LogicUnity.CrossRepo.RoadCrossRootEpsNext
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product (epsStep factorRows)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen (tabS nameCl)
def tb := aboveCoreTab epsStep
def st : Pat := [([],0),([0,1],1),([0,1,2],2)]
#eval rootZero
#eval factorRows
#eval (epsStep 9)
-- different entries among the first 6000 places, with the first place
def firsts (N : ℕ) : List (ℕ × Pat) := ((List.range N).foldl (fun (l : List (ℕ × Pat)) k => let U := tb k; if l.any (·.2 == U) then l else (k,U)::l) []).reverse
def fs := firsts 6000
#eval fs.map fun (k,U) => (k,U.length)
#eval fs.take 6
