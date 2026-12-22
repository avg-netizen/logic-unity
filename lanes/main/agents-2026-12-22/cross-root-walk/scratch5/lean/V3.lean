import LogicUnity.CrossRepo.RoadCrossRootWalkInverse
import LogicUnity.CrossRepo.RoadCrossRootWalkParseRun
/-! The clause with no scan, run by the interpreter on raw limit tapes. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def s5 : Src := Src.ofNat 5 5
def wBig : SegE (Option Src) := .cat wS (.atom (some s5))
#eval IO.println ("cap2 same as allWP 4: " ++ toString (decide (allWS (closeW first (.cap (.cap wS))) 29 = some (0,cap2Walk))))
#eval IO.println ("six same as allWP 4: " ++ toString (decide (allWS (closeW first wSix) 38 = some (0,sixWalk))))
#eval IO.println ("raise same as allWP 4: " ++ toString (decide (allWS (closeW tRaise wRaise) 54 = some (1,raiseWordWalk))))
#eval IO.println ("letter of code 5: rows " ++ toString (closeW first wBig).length ++ " allWP 4 " ++
  toString ((allWP 4 (closeW first wBig) 60).isSome) ++ " allWP 6 " ++
  toString ((allWP 6 (closeW first wBig) 60).isSome) ++ " allWS at fuel 20,30,40,60: " ++
  toString ([20,30,40,60].map fun f => (allWS (closeW first wBig) f).map fun i => (i.1,i.2.length)))
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
