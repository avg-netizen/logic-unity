import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
def pp : Src := Src.ofNat 4 4
#eval IO.println ("unpair 20: " ++ toString (Nat.unpair 20) ++ " code " ++ toString pp.code)
#eval IO.println ("lv4: " ++ toString pp.lv4)
#eval IO.println ("im4 rows: " ++ toString (Src.im4 epsStep pp).length)
#eval IO.println ("gStep rows: " ++ toString (gStep pp .seed 30).length)
#eval IO.println ("trySR: " ++ toString (trySR (first.tape epsStep) 21 pp .seed (.atom ())).isSome)
#eval IO.println ("bodySR 20: " ++ toString (bodySR (first.tape epsStep) 21 20).isSome)
#eval IO.println ("bodyAR 20: " ++ toString (bodyAR (first.tape epsStep) 21 20).isSome)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
