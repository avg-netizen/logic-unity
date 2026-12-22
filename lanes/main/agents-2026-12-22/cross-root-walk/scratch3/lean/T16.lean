import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
#eval IO.println ("small code 3 has note 1: " ++ toString (decide ((smallAt 3).2 = NONote.ofNat 1))
  ++ "; code 123 has note 2: " ++ toString (decide ((smallAt 123).2 = NONote.ofNat 2))
  ++ "; code 221592999 has note 3: " ++ toString (decide ((smallAt 221592999).2 = NONote.ofNat 3))
  ++ " with " ++ toString (smallAt 221592999).1.length ++ " rows"
  ++ "; code 312971484 has note 3: " ++ toString (decide ((smallAt 312971484).2 = NONote.ofNat 3)))
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
