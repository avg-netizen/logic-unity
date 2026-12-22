import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
#eval IO.println ("a firstC 20 first: " ++ toString (firstC 20 (first.tape epsStep)).isSome)
#eval IO.println ("b navT 20 root0 -> first.tape: " ++ toString (navT 20 (family epsStep 0) (first.tape epsStep)).isSome)
#eval IO.println ("c navT 20 root1 -> first.tape: " ++ toString (navT 20 (family epsStep 1) (first.tape epsStep)).isSome)
#eval IO.println ("d navT 20 root5 -> first.tape: " ++ toString (navT 20 (family epsStep 5) (first.tape epsStep)).isSome)
#eval IO.println ("e describe endTape: " ++ toString (Mixed.Normal.describe (epsStep 5) endTape).isSome)
#eval IO.println ("f sameGR 5 endTape: " ++ toString (sameGR endTape 5).isSome)
#eval IO.println ("g allWR 5 endTape: " ++ toString (allWR endTape 5).isSome)
#eval IO.println ("h endpointE 5 endTape: " ++ toString (endpointE epsStep 5 endTape).isSome)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
