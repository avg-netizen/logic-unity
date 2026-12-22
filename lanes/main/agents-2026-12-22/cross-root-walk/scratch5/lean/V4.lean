import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootWalkParseRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def s5 : Src := Src.ofNat 5 5
def wBig : SegE (Option Src) := .cat wS (.atom (some s5))
#eval IO.println ("letter of code 5: read sources " ++ toString ((stepS (segOf (closeW first wBig))).map fun r => (r.1.code,r.2.code)) ++
  " word read " ++ toString ((parseS (gStep .seed .seed) 200 (slot (baseOf (closeW first wBig))) (segOf (closeW first wBig)) []).isSome) ++
  " allWS at fuel 100,200: " ++
  toString ([100,200].map fun f => (allWS (closeW first wBig) f).map fun i => (i.1,i.2.length)) ++
  " allWP 6 at 200: " ++ toString ((allWP 6 (closeW first wBig) 200).isSome))
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
