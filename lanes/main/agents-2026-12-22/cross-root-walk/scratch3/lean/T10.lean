import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
#eval IO.println ("first limitR 21: " ++ toString (limitR (first.tape epsStep) 21).isSome)
#eval IO.println ("first endpointE 21: " ++ toString (endpointE epsStep 21 (first.tape epsStep)).isSome)
#eval IO.println ("first limitR 23: " ++ toString (limitR (first.tape epsStep) 23).isSome)
#eval IO.println ("first endpointE 23: " ++ toString (endpointE epsStep 23 (first.tape epsStep)).isSome)
#eval IO.println ("first limitR 25: " ++ toString (limitR (first.tape epsStep) 25).isSome)
#eval IO.println ("first endpointE 25: " ++ toString (endpointE epsStep 25 (first.tape epsStep)).isSome)
#eval IO.println ("first limitR 26: " ++ toString (limitR (first.tape epsStep) 26).isSome)
#eval IO.println ("first endpointE 26: " ++ toString (endpointE epsStep 26 (first.tape epsStep)).isSome)
#eval IO.println ("missed sameGR 20: " ++ toString (sameGR (missed epsStep) 20).isSome)
#eval IO.println ("missed sameGR 24: " ++ toString (sameGR (missed epsStep) 24).isSome)
#eval IO.println ("missed sameGR 28: " ++ toString (sameGR (missed epsStep) 28).isSome)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
