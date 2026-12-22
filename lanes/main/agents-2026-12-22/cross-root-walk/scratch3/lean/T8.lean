import LogicUnity.CrossRepo.RoadCrossRootWalkName
import LogicUnity.CrossRepo.RoadCrossRootWalkHalt
import LogicUnity.CrossRepo.RoadCrossRootWalkAllRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => ".call " ++ toString i
  | .cut k => ".cut " ++ toString k
def lst (ms : List Step) : String := "[" ++ ",".intercalate (ms.map stepStr) ++ "]"
def leastF (p : ℕ → Bool) (lo hi : ℕ) : Option ℕ := ((List.range hi).drop lo).find? p
def endTape : Pat := (cwalk (family epsStep 0) [.call 0,.call 0]).getD []
def endTape3 : Pat := (cwalk (family epsStep 0) [.call 0,.call 0,.cut 27,.call 0]).getD []
def show5 (name : String) (P : Pat) (lo hi : ℕ) : String :=
  match leastF (fun f => (nameR f P).isSome) lo hi with
  | none => name ++ ": rows " ++ toString P.length ++ ": no result for fuel in [" ++ toString lo ++ "," ++ toString hi ++ ")"
  | some f =>
    let k := (nameR f P).getD (9,[])
    name ++ ": rows " ++ toString P.length ++ " case " ++ toString (repr (Raw.case P)) ++ " least fuel " ++ toString f ++ " root " ++ toString k.1
      ++ " steps " ++ toString k.2.length ++ "\n  " ++ lst k.2
#eval IO.println (show5 "first.tape" (first.tape epsStep) 20 40)
#eval IO.println (show5 "missed" (missed epsStep) 20 40)
#eval IO.println (show5 "endTape (after two calls)" endTape 0 20)
#eval IO.println (show5 "endTape3" endTape3 0 20)
#eval IO.println (show5 "root 0" (family epsStep 0) 0 20)
#eval IO.println (show5 "stem ++ pb 0" (stem ++ pb epsStep 0) 0 20)
#eval IO.println ("navD on endTape: " ++ toString ((navD 60 (family epsStep 0) endTape).map (fun r => r.isSome))
  ++ "; on endTape3: " ++ toString ((navD 60 (family epsStep 0) endTape3).map (fun r => r.isSome))
  ++ "; endTape rows " ++ toString endTape.length ++ "; equals self_step tape: "
  ++ toString (decide (endTape = stem ++ (pb epsStep 0 ++ Product.attach (atBlock (pb epsStep 0)) epsStep (slot (pb epsStep 0))))))
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
