import LogicUnity.CrossRepo.RoadCrossRootWalkSmall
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
def show6 (name : String) (M : Mixed) (e : SegE (Option Src)) (lo hi : ℕ) : String :=
  let P := closeW M e
  match leastF (fun f => (tryAQ P f .seed .seed e).isSome) lo hi with
  | none => name ++ ": rows " ++ toString P.length ++ ": no result for fuel in [" ++ toString lo ++ "," ++ toString hi ++ ")"
  | some f =>
    let k := (tryAQ P f .seed .seed e).getD (9,[])
    name ++ ": rows " ++ toString P.length ++ " least fuel " ++ toString f ++ " root " ++ toString k.1
      ++ " steps " ++ toString k.2.length ++ "\n  " ++ lst k.2
#eval IO.println (show6 "cap(cap(s)) over first" first (.cap (.cap (.atom none))) 20 50)
#eval IO.println (show6 "cap^3(s) over first" first (.cap (.cap (.cap (.atom none)))) 20 50)
#eval IO.println (show6 "s·x over first" first (.cat (.atom none) (.atom (some .seed))) 20 50)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
