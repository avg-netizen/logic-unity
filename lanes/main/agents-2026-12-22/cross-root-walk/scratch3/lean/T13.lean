import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
#eval IO.println ("sameGR 20: " ++ toString (sameGR (first.tape epsStep) 20).isSome)
#eval IO.println ("allWR 20: " ++ toString (allWR (first.tape epsStep) 20).isSome)
#eval IO.println ("sameGR 21: " ++ toString (sameGR (first.tape epsStep) 21).isSome)
#eval IO.println ("allWR 21: " ++ toString (allWR (first.tape epsStep) 21).isSome)
#eval IO.println ("limitR 21: " ++ toString (limitR (first.tape epsStep) 21).isSome)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
