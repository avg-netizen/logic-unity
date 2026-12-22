import LogicUnity.CrossRepo.RoadCrossRootWalkNormal
import LogicUnity.CrossRepo.RoadCrossRootWalkExec
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => ".call " ++ toString i
  | .cut k => ".cut " ++ toString k
def lst (ms : List Step) : String := "[" ++ ",".intercalate (ms.map stepStr) ++ "]"
def leastF (p : ℕ → Bool) (hi : ℕ) : Option ℕ := (List.range hi).find? p
def atRoot1 (name : String) (U : Pat) : String :=
  match leastF (fun f => (nameFor epsStep f 1 U).isSome) 80 with
  | none => name ++ ": no name at root 1 below fuel 80"
  | some f =>
    let ms := (nameFor epsStep f 1 U).getD []
    match leastF (fun g => (qiNormalizeC epsStep g (1,ms)).isSome) 80 with
    | none => name ++ ": root-1 name fuel " ++ toString f ++ " " ++ lst ms ++ "; normal form: none below 80"
    | some g =>
      let k := (qiNormalizeC epsStep g (1,ms)).getD (9,[])
      name ++ ": root-1 name fuel " ++ toString f ++ " steps " ++ toString ms.length ++ "\n  " ++ lst ms
        ++ "\n  normal form: least fuel " ++ toString g ++ ", root " ++ toString k.1 ++ ", steps "
        ++ toString k.2.length ++ ", = seedWalk " ++ toString (decide (k.2 = seedWalk))
        ++ ", = moveWalk " ++ toString (decide (k.2 = moveWalk))
#eval IO.println (atRoot1 "seed image" (stem ++ factorRows))
#eval IO.println (atRoot1 "image of move seed seed" (stem ++ Src.im4 epsStep (.mv .seed .seed)))
#eval IO.println ("boundary: " ++ toString (leastF (fun f => (nameFor epsStep f 1 (family epsStep 0)).isSome) 80)
  ++ " " ++ lst ((nameFor epsStep 40 1 (family epsStep 0)).getD []))
#eval IO.println ("raise: " ++ toString (leastF (fun g => (qiNormalizeC epsStep g (1,raiseWalk)).isSome) 80)
  ++ " same " ++ toString (decide (qiNormalizeC epsStep 60 (1,raiseWalk) = some (1,raiseWalk))))
#eval IO.println ("seed0: " ++ toString (leastF (fun g => (qiNormalizeC epsStep g (0,seedWalk)).isSome) 80)
  ++ " same " ++ toString (decide (qiNormalizeC epsStep 60 (0,seedWalk) = some (0,seedWalk))))
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
