import LogicUnity.CrossRepo.RoadCrossRootWalkLimit
import LogicUnity.CrossRepo.RoadCrossRootWalkExec
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => ".call " ++ toString i
  | .cut k => ".cut " ++ toString k
def lst (ms : List Step) : String := "[" ++ ",".intercalate (ms.map stepStr) ++ "]"
def leastF (p : ℕ → Bool) (lo hi : ℕ) : Option ℕ := ((List.range hi).drop lo).find? p
def closeOver (M : Mixed) (e : SegE Unit) : Pat :=
  stem ++ closeAt (M.rows epsStep) (e.den (fun _ => gStep .seed .seed) (slot (M.rows epsStep)))
def show3 (name : String) (P : Pat) (lo hi : ℕ) : String :=
  match leastF (fun f => (sameGR P f).isSome) lo hi with
  | none => name ++ ": rows " ++ toString P.length ++ ": no result for fuel in [" ++ toString lo ++ "," ++ toString hi ++ ")"
  | some f =>
    let k := (sameGR P f).getD (9,[])
    name ++ ": rows " ++ toString P.length ++ " least fuel " ++ toString f ++ " root " ++ toString k.1
      ++ " steps " ++ toString k.2.length ++ " = twinWalk " ++ toString (decide (k.2 = twinWalk)) ++ "\n  " ++ lst k.2
#eval IO.println ("missed is closeOver first atom: " ++ toString (decide (missed epsStep = closeOver first (.atom ()))))
#eval IO.println (show3 "missed" (missed epsStep) 20 40)
#eval IO.println (show3 "(ss)" (closeOver first (.cat (.atom ()) (.atom ()))) 20 60)
#eval IO.println (show3 "cap(s)" (closeOver first (.cap (.atom ()))) 82 100)
#eval IO.println (show3 "letter base, s" (closeOver letterSrc (.atom ())) 20 60)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
