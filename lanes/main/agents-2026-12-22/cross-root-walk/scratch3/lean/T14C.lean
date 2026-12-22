import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
#eval IO.println ("sameGR missed 28: " ++ toString (sameGR (missed epsStep) 28).isSome)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
